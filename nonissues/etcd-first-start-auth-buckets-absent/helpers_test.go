// Package restlaw: crash tests of etcd's backend "rest" buckets (lease, alarm,
// auth*, members, members_removed, cluster). They run a failpoint-enabled etcd
// binary (ETCD_BIN, built with gofail enabled) as a subprocess, crash it with a
// gofail panic, restart it, and inspect the bbolt file and the client API.
package restlaw

import (
	"bytes"
	"context"
	"encoding/binary"
	"fmt"
	"os"
	"net/http"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
	"syscall"
	"testing"
	"time"

	bolt "go.etcd.io/bbolt"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.uber.org/zap"
)

func etcdBin(t *testing.T) string {
	b := os.Getenv("ETCD_BIN")
	if b == "" {
		t.Skip("ETCD_BIN not set")
	}
	return b
}

type proc struct {
	cmd     *exec.Cmd
	logPath string
	done    chan error
	client  string
}

var portBase = 24000

// start runs one etcd member (a single-member cluster, or a member of
// `initialCluster`) with the failpoints `fp`.
func start(t *testing.T, bin, dir, name string, idx int, initialCluster, state, fp string, extra ...string) *proc {
	return startE(t, bin, dir, name, idx, initialCluster, state, fp, nil, extra...)
}

// startE is start with extra environment variables.
func startE(t *testing.T, bin, dir, name string, idx int, initialCluster, state, fp string, xenv []string, extra ...string) *proc {
	cport := portBase + 10*idx
	pport := cport + 1
	curl := fmt.Sprintf("http://127.0.0.1:%d", cport)
	purl := fmt.Sprintf("http://127.0.0.1:%d", pport)
	if initialCluster == "" {
		initialCluster = fmt.Sprintf("%s=%s", name, purl)
	}
	args := []string{
		"--name", name, "--data-dir", dir,
		"--listen-client-urls", curl, "--advertise-client-urls", curl,
		"--listen-peer-urls", purl, "--initial-advertise-peer-urls", purl,
		"--initial-cluster", initialCluster, "--initial-cluster-state", state,
		"--log-level", "info",
	}
	args = append(args, extra...)
	logPath := filepath.Join(filepath.Dir(dir), fmt.Sprintf("%s-%d.log", filepath.Base(dir), time.Now().UnixNano()))
	lf, err := os.Create(logPath)
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(bin, args...)
	cmd.Stdout = lf
	cmd.Stderr = lf
	env := os.Environ()
	if fp != "" {
		env = append(env, "GOFAIL_FAILPOINTS="+fp)
	}
	env = append(env, xenv...)
	cmd.Env = env
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	p := &proc{cmd: cmd, logPath: logPath, done: make(chan error, 1), client: curl}
	go func() { p.done <- cmd.Wait(); lf.Close() }()
	t.Cleanup(func() { p.kill() })
	return p
}

func (p *proc) kill() {
	if p.cmd.ProcessState == nil {
		p.cmd.Process.Signal(syscall.SIGKILL)
		select {
		case <-p.done:
		case <-time.After(5 * time.Second):
		}
	}
}

// waitExit waits for the process to exit; false if it is still running after d.
func (p *proc) waitExit(d time.Duration) (bool, error) {
	select {
	case err := <-p.done:
		return true, err
	case <-time.After(d):
		return false, nil
	}
}

func (p *proc) logTail(n int) string {
	b, _ := os.ReadFile(p.logPath)
	lines := strings.Split(string(b), "\n")
	if len(lines) > n {
		lines = lines[len(lines)-n:]
	}
	return strings.Join(lines, "\n")
}

func (p *proc) logHas(s string) bool {
	b, _ := os.ReadFile(p.logPath)
	return bytes.Contains(b, []byte(s))
}

func (p *proc) clientOrFail(t *testing.T) *clientv3.Client {
	c, err := clientv3.New(clientv3.Config{Endpoints: []string{p.client}, DialTimeout: 5 * time.Second, Logger: zap.NewNop()})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close() })
	return c
}

// waitReady waits until a linearizable Get succeeds.
func (p *proc) waitReady(t *testing.T, c *clientv3.Client, d time.Duration) error {
	deadline := time.Now().Add(d)
	var err error
	for time.Now().Before(deadline) {
		select {
		case e := <-p.done:
			p.done <- e
			return fmt.Errorf("etcd exited: %v\n%s", e, p.logTail(30))
		default:
		}
		ctx, cancel := context.WithTimeout(context.Background(), time.Second)
		_, err = c.Get(ctx, "ready-probe")
		cancel()
		if err == nil {
			return nil
		}
		time.Sleep(200 * time.Millisecond)
	}
	return fmt.Errorf("not ready after %v: %v", d, err)
}

// dbDump is a summary of the backend's rest buckets and meta.
type dbDump struct {
	Buckets []string
	CI      uint64
	CIOK    bool
	Term    uint64
	Rest    map[string][]string // bucket -> "key=value(hex/short)"
}

func dumpDB(t *testing.T, dir string) dbDump {
	path := filepath.Join(dir, "member", "snap", "db")
	db, err := bolt.Open(path, 0o600, &bolt.Options{ReadOnly: true, Timeout: 5 * time.Second})
	if err != nil {
		t.Fatalf("open %s: %v", path, err)
	}
	defer db.Close()
	d := dbDump{Rest: map[string][]string{}}
	db.View(func(tx *bolt.Tx) error {
		tx.ForEach(func(name []byte, b *bolt.Bucket) error {
			n := string(name)
			d.Buckets = append(d.Buckets, n)
			switch n {
			case "meta":
				if v := b.Get([]byte("consistent_index")); len(v) == 8 {
					d.CI, d.CIOK = binary.BigEndian.Uint64(v), true
				}
				if v := b.Get([]byte("term")); len(v) == 8 {
					d.Term = binary.BigEndian.Uint64(v)
				}
				fallthrough
			case "lease", "alarm", "auth", "authUsers", "authRoles", "members", "members_removed", "cluster":
				b.ForEach(func(k, v []byte) error {
					d.Rest[n] = append(d.Rest[n], fmt.Sprintf("%q=%s", k, short(v)))
					return nil
				})
			}
			return nil
		})
		return nil
	})
	sort.Strings(d.Buckets)
	return d
}

func short(v []byte) string {
	printable := true
	for _, c := range v {
		if c < 0x20 || c > 0x7e {
			printable = false
		}
	}
	if printable && len(v) < 200 {
		return fmt.Sprintf("%q", v)
	}
	if len(v) > 64 {
		return fmt.Sprintf("%x...(%d bytes)", v[:64], len(v))
	}
	return fmt.Sprintf("%x", v)
}

func (d dbDump) has(b string) bool {
	for _, x := range d.Buckets {
		if x == b {
			return true
		}
	}
	return false
}

func (d dbDump) String() string {
	var sb strings.Builder
	fmt.Fprintf(&sb, "buckets=%v ci=%d(set=%v) term=%d\n", d.Buckets, d.CI, d.CIOK, d.Term)
	keys := make([]string, 0, len(d.Rest))
	for k := range d.Rest {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		fmt.Fprintf(&sb, "  %s: %v\n", k, d.Rest[k])
	}
	return sb.String()
}

// keepDir is a fresh directory under $RESTLAW_OUT (kept after the test, for
// its logs and data), or a t.TempDir.
func keepDir(t *testing.T, name string) string {
	out := os.Getenv("RESTLAW_OUT")
	if out == "" {
		return t.TempDir()
	}
	d := filepath.Join(out, name)
	os.RemoveAll(d)
	if err := os.MkdirAll(d, 0o755); err != nil {
		t.Fatal(err)
	}
	return d
}

// gofailPut sets failpoint name to term through gofail's HTTP endpoint.
func gofailPut(t *testing.T, addr, name, term string) {
	req, _ := http.NewRequest(http.MethodPut, "http://"+addr+"/"+name, strings.NewReader(term))
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	if resp.StatusCode/100 != 2 {
		t.Fatalf("gofail PUT %s: %s", name, resp.Status)
	}
}

