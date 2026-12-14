# The private and published runners source this file from the repository root.
# Each step prints `== NAME` as it starts and its result, with its time, as it ends. A failed
# step does not stop the run: its name is added to `failed`, and a step that cannot run here to
# `skipped`, for the run to name at its end.
#
# A step runs in a process group and session of its own under `engine/gate.py --within`, which
# stops that group, TERM and then KILL, when the step's deadline passes; the step then fails with
# exit 124. SIGINT, SIGTERM or SIGHUP sent to the run's process group, as a terminal's interrupt key
# sends SIGINT, stops the running step's group the same way, and the run ends with it.

# The slowest step on record took 9,581 s (sealed core controls, cold). Allow 2.25 times that.
step_deadline=21600

failed=()
skipped=()

# step NAME COMMAND...: run one step within `step_deadline` seconds, reporting its start, its
# result, and its time.
step() {
  step_within "$step_deadline" "$@"
}

# step_within SECONDS NAME COMMAND...: run one step within SECONDS, reporting as `step` does.
step_within() {
  local deadline=$1 name=$2 started=$SECONDS status
  shift 2
  echo "== $name"
  engine/gate.py --within "$deadline" -- "$@"
  status=$?
  if [ "$status" -eq 0 ]; then
    echo "== $name: passed in $((SECONDS - started)) s"
  else
    echo "== $name: FAILED with exit $status in $((SECONDS - started)) s"
    failed+=("$name")
  fi
}

# skip NAME WHY: a step that cannot run here, said as it would have started.
skip() {
  echo "== $1: skipped: $2"
  skipped+=("$1")
}
