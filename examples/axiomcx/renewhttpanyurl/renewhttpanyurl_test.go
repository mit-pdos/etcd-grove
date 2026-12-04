package renewhttpanyurl

import (
	"os"
	"os/exec"
	"strings"
	"testing"
)

// The panic is in the HTTP handler's goroutine: run Main in a child process and check it dies
// with that panic.
func TestMainPanics(t *testing.T) {
	if os.Getenv("RENEWHTTPANYURL_CHILD") == "1" {
		Main()
		return
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestMainPanics$")
	cmd.Env = append(os.Environ(), "RENEWHTTPANYURL_CHILD=1")
	out, err := cmd.CombinedOutput()
	t.Logf("child: %v\n%s", err, firstLines(string(out), 6))
	if err == nil || !strings.Contains(string(out), "renewhttpanyurl: the handler got a request its address's protocol excludes") {
		t.Fatalf("Main did not panic as expected:\n%s", out)
	}
}

func firstLines(s string, n int) string {
	ls := strings.SplitN(s, "\n", n+1)
	if len(ls) > n {
		ls = ls[:n]
	}
	return strings.Join(ls, "\n")
}
