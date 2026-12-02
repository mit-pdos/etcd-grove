package main

import (
	"bytes"
	"fmt"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
)

// TestEpochSummaryFewReplicas runs QuePaxa as integration-test/safety-test.sh does, with 1, 2 and 3
// replicas on this host: the replica and client binaries of this module, a configuration in
// configuration/config-generate.py's format, every replica started with leader mode 2 (MAB) and
// the resident key-value store (benchmark 0, keys of 8 bytes, the defaults), bootstrapped by a
// status client (operation 1), then one request client. No replica may exit.
//
// Epochs of 2 slots (--epochSize 2) make the leader-sequence summary appear from slot 4N on (with
// the default of 100, from slot 200N on). (Epochs of 1 slot fail sooner, on another bug: epoch 0 is
// slot 0 alone, which never ends, so calculateSequence divides by a count of zero.)
func TestEpochSummaryFewReplicas(t *testing.T) {
	if testing.Short() {
		t.Skip("starts replica and client processes")
	}
	bin := t.TempDir()
	for _, p := range []string{"replica", "client"} {
		out, err := exec.Command("go", "build", "-o", filepath.Join(bin, p), "raxos/"+p).CombinedOutput()
		if err != nil {
			t.Fatalf("go build raxos/%s: %v\n%s", p, err, out)
		}
	}
	for _, n := range []int{1, 2, 3} {
		t.Run(fmt.Sprintf("replicas=%d", n), func(t *testing.T) { runEpochSummary(t, bin, n) })
	}
}

// freePort is a TCP port of 127.0.0.1 nobody listens on now.
func freePort(t *testing.T) int {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	return l.Addr().(*net.TCPAddr).Port
}

func runEpochSummary(t *testing.T, bin string, n int) {
	dir := t.TempDir()
	var cfg strings.Builder
	cfg.WriteString("peers:\n")
	for j := 1; j <= n; j++ {
		fmt.Fprintf(&cfg, "   - name: %d\n     ip: 127.0.0.1\n     proxyport: %d\n     recorderport: %d\n",
			j, freePort(t), freePort(t))
	}
	fmt.Fprintf(&cfg, "\nclients:\n   - name: 21\n     ip: 127.0.0.1\n     clientport: %d\n", freePort(t))
	cfgFile := filepath.Join(dir, "configuration.yml")
	if err := os.WriteFile(cfgFile, []byte(cfg.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	logs := dir + "/"

	type exit struct {
		name int
		err  error
		out  *bytes.Buffer
	}
	exited := make(chan exit, n)
	for j := 1; j <= n; j++ {
		cmd := exec.Command(filepath.Join(bin, "replica"), "--config", cfgFile, "--name", strconv.Itoa(j),
			"--logFilePath", logs, "--leaderMode", "2", "--epochSize", "2", "--pipelineLength", "1",
			"--leaderTimeout", "5000", "--batchSize", "1", "--batchTime", "100")
		out := &bytes.Buffer{}
		cmd.Stdout, cmd.Stderr = out, out
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		defer cmd.Process.Kill()
		go func(j int) { exited <- exit{j, cmd.Wait(), out} }(j)
	}
	client := func(args ...string) *exec.Cmd {
		cmd := exec.Command(filepath.Join(bin, "client"), append([]string{"--config", cfgFile, "--name", "21",
			"--logFilePath", logs}, args...)...)
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		return cmd
	}
	time.Sleep(3 * time.Second)
	status := client("--requestType", "status", "--operationType", "1")
	defer status.Process.Kill()
	time.Sleep(8 * time.Second) // the status client waits 5 s for its connections, then bootstraps
	status.Process.Kill()
	status.Wait()
	req := client("--requestType", "request", "--testDuration", "5", "--arrivalRate", "200",
		"--batchSize", "1", "--batchTime", "100", "--window", "10")
	defer req.Process.Kill()

	select {
	case e := <-exited:
		out := e.out.String()
		if k := strings.Index(out, "panic:"); k >= 0 {
			out = out[k:]
		}
		if lines := strings.SplitN(out, "\n", 12); len(lines) > 11 {
			out = strings.Join(lines[:11], "\n")
		}
		t.Fatalf("%d replicas: replica %d exited (%v):\n%s", n, e.name, e.err, out)
	case <-time.After(15 * time.Second):
		t.Logf("%d replicas: no replica exited", n)
	}
}
