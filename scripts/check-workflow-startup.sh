#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
#
# check-workflow-startup.sh: fail when a workflow has stopped STARTING.
#
# A run that GitHub refuses at startup creates no job, so it reports no failing
# check anywhere: the gate it carries simply stops running, and nothing turns
# red. Measured on this repository: Governance, Hypatia Security Scan, Mirror,
# OSSF Scorecard and Secret Scanner were refused from about 2026-12-02 by a
# change outside the repository, and nothing showed it for three weeks
# (pull request 133 and the record that follows it).
#
# For each named workflow file this reads the newest completed run on BRANCH
# that the repository itself made: not a pull-request run, and with this
# repository as its head repository. The runs API's `branch=` filter matches the
# head branch's NAME only, so a pull request from a fork's `main` matches it too
# and could otherwise be judged in place of the default branch's own run. It
# refuses:
#   * conclusion `startup_failure`;
#   * conclusion `failure` with zero jobs (the other startup signature: a
#     callee lock the runner rejects ends this way, measured on da2c748);
#   * no completed run on BRANCH at all (no evidence is not a pass);
#   * a newest run older than MAX_AGE_DAYS (a stale signal is not a pass).
# A run that started and then failed is NOT refused here: its jobs ran, and
# the failure is that workflow's own, reported by its own check.
#
# Usage: check-workflow-startup.sh [--branch B] [--max-age-days N] OWNER/REPO WORKFLOW.yml...
# Exit:  0 every workflow starts; 1 at least one does not; 2 not inspected
#        (bad usage, API error, unreadable answer). Never 0 when unsure.
#
# GH names the GitHub CLI (default `gh`); it must accept `api PATH`. Tests set
# it to a stub. STARTUP_GUARD_NOW (epoch seconds) fixes "now" for tests.

set -uo pipefail

GH="${GH:-gh}"
BRANCH="main"
MAX_AGE_DAYS=30
# How many newest completed runs to search for one the repository itself made.
PAGE=30

usage() {
  echo "usage: $0 [--branch B] [--max-age-days N] OWNER/REPO WORKFLOW.yml..." >&2
  exit 2
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --branch) [ "$#" -ge 2 ] || usage; BRANCH="$2"; shift 2 ;;
    --max-age-days) [ "$#" -ge 2 ] || usage; MAX_AGE_DAYS="$2"; shift 2 ;;
    --) shift; break ;;
    -*) usage ;;
    *) break ;;
  esac
done

[ "$#" -ge 2 ] || usage
REPO="$1"; shift
[[ "$REPO" =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$ ]] || { echo "check-workflow-startup: bad repository '$REPO'" >&2; exit 2; }
[[ "$MAX_AGE_DAYS" =~ ^[0-9]+$ ]] && [ "$MAX_AGE_DAYS" -gt 0 ] || { echo "check-workflow-startup: --max-age-days must be a positive integer" >&2; exit 2; }
command -v jq >/dev/null 2>&1 || { echo "check-workflow-startup: jq is required" >&2; exit 2; }

NOW="${STARTUP_GUARD_NOW:-$(date -u +%s)}"
MAX_AGE_S=$((MAX_AGE_DAYS * 86400))

refused=0
uninspected=0

report() {
  # report LEVEL WORKFLOW MESSAGE: LEVEL is ok, refused or uninspected.
  local level="$1" wf="$2" msg="$3"
  case "$level" in
    ok) printf 'OK          %s: %s\n' "$wf" "$msg" ;;
    refused) printf 'REFUSED     %s: %s\n' "$wf" "$msg"
             [ -n "${GITHUB_ACTIONS:-}" ] && printf '::error title=%s does not start::%s\n' "$wf" "$msg"
             refused=$((refused + 1)) ;;
    uninspected) printf 'UNINSPECTED %s: %s\n' "$wf" "$msg"
             [ -n "${GITHUB_ACTIONS:-}" ] && printf '::error title=%s not inspected::%s\n' "$wf" "$msg"
             uninspected=$((uninspected + 1)) ;;
  esac
  if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
    printf '| `%s` | %s | %s |\n' "$wf" "$level" "$msg" >>"$GITHUB_STEP_SUMMARY"
  fi
}

if [ -n "${GITHUB_STEP_SUMMARY:-}" ]; then
  printf '## Do the gate workflows start?\n\nNewest completed run of each on `%s`.\n\n| workflow | verdict | detail |\n|---|---|---|\n' "$BRANCH" >>"$GITHUB_STEP_SUMMARY"
fi

for wf in "$@"; do
  if [[ ! "$wf" =~ ^[A-Za-z0-9_.-]+\.ya?ml$ ]]; then
    report uninspected "$wf" "not a workflow file name"
    continue
  fi

  if ! runs="$("$GH" api "repos/$REPO/actions/workflows/$wf/runs?branch=$BRANCH&status=completed&per_page=$PAGE" 2>&1)"; then
    report uninspected "$wf" "the runs API call failed: $(printf '%s' "$runs" | head -c 200)"
    continue
  fi
  # Runs come newest first. Keep the first that is not a pull-request event and
  # whose head repository is the repository the run belongs to (a fork's head
  # differs; the API spells both the same way, so the comparison is exact).
  if ! run="$(jq -ce '.workflow_runs | if type == "array" then
        (map(select((.event | IN("pull_request", "pull_request_target") | not)
                    and .head_repository.full_name != null
                    and .head_repository.full_name == .repository.full_name)) | .[0] // {})
      else error("no workflow_runs") end' <<<"$runs" 2>/dev/null)"; then
    report uninspected "$wf" "the runs API answer is not readable"
    continue
  fi

  id="$(jq -r '.id // empty' <<<"$run")"
  if [ -z "$id" ]; then
    report refused "$wf" "no completed run on $BRANCH made by this repository in the newest $PAGE; no evidence it starts"
    continue
  fi
  conclusion="$(jq -r '.conclusion // "none"' <<<"$run")"
  created="$(jq -r '.created_at // empty' <<<"$run")"
  url="$(jq -r '.html_url // empty' <<<"$run")"

  if ! created_s="$(date -u -d "$created" +%s 2>/dev/null)"; then
    report uninspected "$wf" "run $id has no readable created_at ('$created')"
    continue
  fi

  if [ "$conclusion" = "startup_failure" ]; then
    report refused "$wf" "newest run ended startup_failure, zero jobs ($created, $url)"
    continue
  fi

  if [ "$conclusion" = "failure" ]; then
    if ! jobs="$("$GH" api "repos/$REPO/actions/runs/$id/jobs?per_page=1" 2>&1)"; then
      report uninspected "$wf" "the jobs API call for run $id failed: $(printf '%s' "$jobs" | head -c 200)"
      continue
    fi
    if ! njobs="$(jq -er '.total_count | numbers' <<<"$jobs" 2>/dev/null)"; then
      report uninspected "$wf" "the jobs API answer for run $id is not readable"
      continue
    fi
    if [ "$njobs" -eq 0 ]; then
      report refused "$wf" "newest run ended failure with zero jobs, which is a startup refusal ($created, $url)"
      continue
    fi
  fi

  if [ $((NOW - created_s)) -gt "$MAX_AGE_S" ]; then
    report refused "$wf" "newest completed run on $BRANCH is older than $MAX_AGE_DAYS days ($created); a stale signal is not a pass"
    continue
  fi

  if [ "$conclusion" = "failure" ]; then
    report ok "$wf" "started; it ended failure with jobs, which its own check reports ($created, $url)"
  else
    report ok "$wf" "started; ended $conclusion ($created)"
  fi
done

echo
echo "workflows: $#, refused: $refused, not inspected: $uninspected"
if [ "$uninspected" -gt 0 ]; then
  echo "NOT INSPECTED: a workflow whose runs could not be read is not shown to start." >&2
  exit 2
fi
if [ "$refused" -gt 0 ]; then
  echo "At least one gate workflow is not starting. GitHub gives no reason through the API;" >&2
  echo "see .github/workflows/README.adoc, \"Startup guard\", for the causes measured here." >&2
  exit 1
fi
exit 0
