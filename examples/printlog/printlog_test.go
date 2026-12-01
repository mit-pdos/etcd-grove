package printlog

import (
	"os"
	"os/exec"
	"strings"
	"testing"
)

// childEnv names the root directory when the test binary runs as Main's
// process.
const childEnv = "PRINTLOG_ROOT"

// TestMain runs Main when the test binary is started as the child process.
func TestMain(m *testing.M) {
	if dir := os.Getenv(childEnv); dir != "" {
		Main(dir)
		os.Exit(0)
	}
	os.Exit(m.Run())
}

// TestMainRuns starts Main as a process whose standard output and standard
// error are dir/out.log and dir/errors.log, opened as the shell's
// `>out.log 2>errors.log` opens them, over many runs (each with its own random
// choices). Main must exit normally every time, and every section's output must
// reach the file of its stream: so no section's check is skipped.
func TestMainRuns(t *testing.T) {
	for run := 0; run < 50; run++ {
		dir := t.TempDir()
		out, err := os.OpenFile(dir+"/out.log", os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0o666)
		if err != nil {
			t.Fatal(err)
		}
		errf, err := os.OpenFile(dir+"/errors.log", os.O_WRONLY|os.O_CREATE|os.O_TRUNC, 0o666)
		if err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command(os.Args[0])
		cmd.Env = append(os.Environ(), childEnv+"="+dir)
		cmd.Stdout = out
		cmd.Stderr = errf
		runErr := cmd.Run()
		out.Close()
		errf.Close()
		stdout, _ := os.ReadFile(dir + "/out.log")
		stderr, _ := os.ReadFile(dir + "/errors.log")
		if runErr != nil {
			t.Fatalf("run %d: %v\nstderr:\n%s", run, runErr, stderr)
		}
		for _, want := range []string{"printf ", "println "} {
			if !strings.Contains(string(stdout), want) {
				t.Fatalf("run %d: standard output lacks %q:\n%s", run, want, stdout)
			}
		}
		for _, want := range []string{"printf counted\n", "println counted\n", "default ",
			"other 2", "concurrent ", "stderr ", " std ", "printlog: done "} {
			if !strings.Contains(string(stderr), want) {
				t.Fatalf("run %d: standard error lacks %q:\n%s", run, want, stderr)
			}
		}
		if !strings.HasSuffix(string(stderr), "\n") {
			t.Fatalf("run %d: standard error does not end with a line", run)
		}
	}
}
