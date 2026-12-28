#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Copyright (c) 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
#
# Tests for scripts/check-workflow-startup.sh and the workflow that runs it.
# The GitHub CLI is replaced by a stub that serves fixture files, so these
# tests make no network call.

set -uo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PROJECT_DIR="$(cd "$SCRIPT_DIR/../.." && pwd)"
CHECK="$PROJECT_DIR/scripts/check-workflow-startup.sh"
GUARD="$PROJECT_DIR/.github/workflows/workflow-startup-guard.yml"
LOCK="$PROJECT_DIR/.github/workflows/actions.lock"

PASS=0
FAIL=0
pass() { printf 'PASS: %s\n' "$1"; PASS=$((PASS + 1)); }
fail() { printf 'FAIL: %s\n' "$1" >&2; [ -n "${2:-}" ] && printf '      %s\n' "$2" >&2; FAIL=$((FAIL + 1)); }

TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

# The stub answers `gh api PATH` from $STUB_DIR/<PATH with every non-alnum
# character turned into _>.json. A `.fail` file in its place makes the call
# fail, as an HTTP error would.
cat >"$TMP/gh" <<'STUB'
#!/usr/bin/env bash
[ "$1" = api ] || { echo "stub: only 'api' is supported" >&2; exit 64; }
key="$(printf '%s' "$2" | tr -c 'A-Za-z0-9' '_')"
if [ -f "$STUB_DIR/$key.fail" ]; then cat "$STUB_DIR/$key.fail" >&2; exit 1; fi
[ -f "$STUB_DIR/$key.json" ] || { echo "stub: no fixture for $2" >&2; exit 1; }
cat "$STUB_DIR/$key.json"
STUB
chmod +x "$TMP/gh"

REPO="acme/widget"
NOW_S="$(date -u -d 2026-12-28T00:00:00Z +%s)"

key() { printf '%s' "$1" | tr -c 'A-Za-z0-9' '_'; }
runs_path() { printf 'repos/%s/actions/workflows/%s/runs?branch=main&status=completed&per_page=30' "$REPO" "$1"; }
jobs_path() { printf 'repos/%s/actions/runs/%s/jobs?per_page=1' "$REPO" "$1"; }

# run_json ID CONCLUSION CREATED [EVENT] [HEAD_REPOSITORY]: one run object.
run_json() {
  printf '{"id":%s,"conclusion":"%s","created_at":"%s","html_url":"https://example.invalid/runs/%s","event":"%s","head_repository":{"full_name":"%s"},"repository":{"full_name":"%s"}}' \
    "$1" "$2" "$3" "$1" "${4:-push}" "${5:-$REPO}" "$REPO"
}

# runs_file DIR WORKFLOW RUN_JSON...: the runs answer, newest first.
runs_file() {
  local dir="$1" wf="$2"; shift 2
  mkdir -p "$dir"
  local IFS=,
  printf '{"total_count":%s,"workflow_runs":[%s]}\n' "$#" "$*" >"$dir/$(key "$(runs_path "$wf")").json"
}

# fixture DIR WORKFLOW ID CONCLUSION CREATED [JOBS]: one push run.
fixture() {
  local dir="$1" wf="$2" id="$3" concl="$4" created="$5" jobs="${6:-}"
  runs_file "$dir" "$wf" "$(run_json "$id" "$concl" "$created")"
  if [ -n "$jobs" ]; then
    printf '{"total_count":%s,"jobs":[]}\n' "$jobs" >"$dir/$(key "$(jobs_path "$id")").json"
  fi
}

# run_case NAME EXPECTED_RC EXPECTED_TEXT DIR WORKFLOW...
run_case() {
  local name="$1" want_rc="$2" want_text="$3" dir="$4"; shift 4
  local out rc
  out="$(STUB_DIR="$dir" GH="$TMP/gh" STARTUP_GUARD_NOW="$NOW_S" GITHUB_ACTIONS='' GITHUB_STEP_SUMMARY='' \
    bash "$CHECK" "$REPO" "$@" 2>&1)"
  rc=$?
  if [ "$rc" -ne "$want_rc" ]; then
    fail "$name" "expected exit $want_rc, got $rc: $out"
  elif [ -n "$want_text" ] && ! grep -qF -- "$want_text" <<<"$out"; then
    fail "$name" "output lacks '$want_text': $out"
  else
    pass "$name"
  fi
}

RECENT="2026-12-27T10:00:00Z"
OLD="2026-11-01T10:00:00Z"

d="$TMP/all-ok"; fixture "$d" a.yml 1 success "$RECENT"; fixture "$d" b.yml 2 success "$RECENT"
run_case 'every workflow started: exit 0' 0 'refused: 0' "$d" a.yml b.yml

d="$TMP/startup"; fixture "$d" a.yml 1 success "$RECENT"; fixture "$d" b.yml 2 startup_failure "$RECENT"
run_case 'startup_failure is refused and named' 1 'REFUSED     b.yml: newest run ended startup_failure' "$d" a.yml b.yml

d="$TMP/zero-jobs"; fixture "$d" a.yml 7 failure "$RECENT" 0
run_case 'failure with zero jobs is refused' 1 'failure with zero jobs' "$d" a.yml

d="$TMP/real-failure"; fixture "$d" a.yml 8 failure "$RECENT" 21
run_case 'failure with jobs started: not refused here' 0 'started; it ended failure with jobs' "$d" a.yml

d="$TMP/no-run"; mkdir -p "$d"; printf '{"total_count":0,"workflow_runs":[]}\n' >"$d/$(key "$(runs_path a.yml)").json"
run_case 'no completed run is refused, not passed' 1 'no completed run on main' "$d" a.yml

d="$TMP/stale"; fixture "$d" a.yml 9 success "$OLD"
run_case 'a run older than the age limit is refused' 1 'older than 30 days' "$d" a.yml

d="$TMP/stale-wide"; fixture "$d" a.yml 9 success "$OLD"
STUB_DIR="$d" GH="$TMP/gh" STARTUP_GUARD_NOW="$NOW_S" bash "$CHECK" --max-age-days 90 "$REPO" a.yml >/dev/null 2>&1
[ $? -eq 0 ] && pass '--max-age-days widens the age limit' || fail '--max-age-days widens the age limit'

# A fork pull request from `main` has head_branch main too. Newer than the
# default branch's own refused run, it must not be the run judged.
d="$TMP/fork-pr"; runs_file "$d" a.yml \
  "$(run_json 21 success "$RECENT" pull_request someone/fork)" \
  "$(run_json 20 startup_failure "2026-12-26T10:00:00Z")"
run_case 'a newer fork pull-request run does not hide a refused default-branch run' 1 'REFUSED     a.yml: newest run ended startup_failure' "$d" a.yml

d="$TMP/same-repo-pr"; runs_file "$d" a.yml \
  "$(run_json 31 success "$RECENT" pull_request_target)" \
  "$(run_json 30 startup_failure "2026-12-26T10:00:00Z")"
run_case 'a pull_request_target run is not judged either' 1 'startup_failure' "$d" a.yml

d="$TMP/fork-push"; runs_file "$d" a.yml \
  "$(run_json 41 success "$RECENT" push someone/fork)" \
  "$(run_json 40 startup_failure "2026-12-26T10:00:00Z")"
run_case 'a run whose head is another repository is not judged' 1 'startup_failure' "$d" a.yml

d="$TMP/only-prs"; runs_file "$d" a.yml "$(run_json 51 success "$RECENT" pull_request someone/fork)"
run_case 'only pull-request runs is no evidence: refused' 1 'made by this repository' "$d" a.yml

d="$TMP/schedule"; runs_file "$d" a.yml "$(run_json 61 success "$RECENT" schedule)"
run_case 'a scheduled run on the default branch is judged' 0 'refused: 0' "$d" a.yml

d="$TMP/api-error"; mkdir -p "$d"; echo 'HTTP 403' >"$d/$(key "$(runs_path a.yml)").fail"
run_case 'a failed runs call is not inspected (exit 2)' 2 'UNINSPECTED a.yml' "$d" a.yml

d="$TMP/jobs-error"; fixture "$d" a.yml 10 failure "$RECENT"; echo 'HTTP 500' >"$d/$(key "$(jobs_path 10)").fail"
run_case 'a failed jobs call is not inspected (exit 2)' 2 'jobs API call for run 10 failed' "$d" a.yml

d="$TMP/garbage"; mkdir -p "$d"; echo 'not json' >"$d/$(key "$(runs_path a.yml)").json"
run_case 'an unreadable runs answer is not inspected (exit 2)' 2 'not readable' "$d" a.yml

d="$TMP/no-date"; fixture "$d" a.yml 11 success "yesterday-ish"
run_case 'an unreadable date is not inspected (exit 2)' 2 'no readable created_at' "$d" a.yml

d="$TMP/mixed"; fixture "$d" a.yml 1 startup_failure "$RECENT"; mkdir -p "$d"; echo 'HTTP 502' >"$d/$(key "$(runs_path b.yml)").fail"
run_case 'not inspected outranks refused (exit 2)' 2 'refused: 1, not inspected: 1' "$d" a.yml b.yml

run_case 'no workflows given is a usage error (exit 2)' 2 'usage' "$TMP/all-ok"
run_case 'a name that is not a workflow file is not inspected' 2 'not a workflow file name' "$TMP/all-ok" '../etc/passwd'

# The annotation must reach the job log when running in Actions.
d="$TMP/startup"
out="$(STUB_DIR="$d" GH="$TMP/gh" STARTUP_GUARD_NOW="$NOW_S" GITHUB_ACTIONS=true GITHUB_STEP_SUMMARY="$TMP/summary.md" \
  bash "$CHECK" "$REPO" a.yml b.yml 2>&1)"
grep -qF '::error title=b.yml does not start::' <<<"$out" && pass 'refusal is annotated as ::error in Actions' || fail 'refusal is annotated as ::error in Actions' "$out"
grep -qF '| `b.yml` | refused |' "$TMP/summary.md" && pass 'refusal is written to the step summary' || fail 'refusal is written to the step summary'

# --- Contract: the workflow guards the six standards and OikosBot callers. ---
expected='governance.yml hypatia-scan.yml mirror.yml oikosbot.yml scorecard.yml secret-scanner.yml'
guarded="$(awk '/^[[:space:]]+GUARDED_WORKFLOWS:/{f=1; next} f && /^[[:space:]]+[a-z0-9.-]+\.yml[[:space:]]*$/ {gsub(/[[:space:]]/,""); print; next} f{exit}' "$GUARD" | sort | tr '\n' ' ' | sed 's/ $//')"
if [ "$guarded" = "$expected" ]; then pass 'the guard lists the six gate workflows'; else fail 'the guard lists the six gate workflows' "got '$guarded'"; fi
for wf in $guarded; do
  [ -f "$PROJECT_DIR/.github/workflows/$wf" ] || fail "guarded workflow exists: $wf"
done
pass 'every guarded workflow file exists'

# The guard must be immune to the failure it detects: no `uses:` at all, so
# no Actions policy and no lock record can stop it from starting.
if grep -qE '^[[:space:]]*-?[[:space:]]*uses:' "$GUARD"; then fail 'the guard has no uses:'; else pass 'the guard has no uses:'; fi
grep -qx "    '.github/workflows/workflow-startup-guard.yml': \[\]" "$LOCK" \
  && pass 'actions.lock keys the guard with an empty list' || fail 'actions.lock keys the guard with an empty list'
grep -qE '^[[:space:]]+actions: read' "$GUARD" && pass 'the guard can read Actions runs' || fail 'the guard can read Actions runs'
grep -qE "^[[:space:]]+- cron: " "$GUARD" && pass 'the guard runs on a schedule' || fail 'the guard runs on a schedule'

printf '\nworkflow-startup-guard tests: %d passed, %d failed\n' "$PASS" "$FAIL"
exit "$FAIL"
