// Package maindebugpaths: the evidence for section 17's B2 and B3 (notes/real-startup-plan.md; coordinator-E's
// option (a), #102 8153410300, with zeldovich-4's correction 8153425735). It runs etcd's real main as the
// deployment's member runs it (server.EtcdMain, so the command line server.Args, in a process of its own: main
// never returns) and asks every listener it opens (the peer and the client address; Args has no metrics address
// under main, since a member with a health address runs MainLogger) for the pages that the two omitted
// initializers register on http.DefaultServeMux: x/net/trace's /debug/requests and /debug/events, and expvar's
// /debug/vars. No listener serves http.DefaultServeMux, so the first two are 404 everywhere, and so is
// /debug/vars on the peer port; on the client port /debug/vars is etcd's own handler (embed's
// etcdhttp.HandleDebug, serveVars), which answers 200 with expvar's variables, cmdline and memstats included:
// the model's opaque serveVars.body, which no proof can run. pprof's pages (/debug/pprof/, registered on
// http.DefaultServeMux by net/http/pprof's initializer, and on the client mux only under --enable-pprof or
// --log-level=debug) are 404 too.
package maindebugpaths

import (
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/server"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

const runVar = "MAINDEBUGPATHS_MEMBER" // name,peer,client: run the member in this process

func TestMain(m *testing.M) {
	if v := os.Getenv(runVar); v != "" {
		f := strings.Split(v, ",")
		c := server.Config{Name: f[0], Peer: f[1], Client: f[2],
			Cluster: []server.Peer{{Name: f[0], Addr: f[1]}}, Token: "maindebugpaths",
			SnapCount: 10000, CatchUp: 5000, InitialCorruptCheck: true}
		server.EtcdMain(c) // returns only if a check of the environment refuses
		fmt.Fprintln(os.Stderr, "EtcdMain returned")
		os.Exit(3)
	}
	os.Exit(m.Run())
}

func freeAddr(t *testing.T) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	return l.Addr().String()
}

func get(t *testing.T, url string) (int, string) {
	r, err := http.Get(url)
	if err != nil {
		return 0, err.Error()
	}
	defer r.Body.Close()
	b, _ := io.ReadAll(r.Body)
	return r.StatusCode, string(b)
}

func TestDebugPaths(t *testing.T) {
	name := fmt.Sprintf("maindebugpaths%d", os.Getpid())
	data := filepath.Join(etcdstart.DataBase, name+".etcd")
	wal := filepath.Join(etcdstart.WALBase, name+".etcd")
	for _, d := range []string{data, wal} {
		os.RemoveAll(d)
		if err := os.MkdirAll(d, 0o700); err != nil {
			t.Fatal(err)
		}
		defer os.RemoveAll(d)
	}
	peer, client := freeAddr(t), freeAddr(t)
	var env []string // the member's checks refuse ETCD_*, proxies and NOTIFY_SOCKET
	for _, e := range os.Environ() {
		k := strings.SplitN(e, "=", 2)[0]
		if strings.HasPrefix(k, "ETCD_") || k == "NOTIFY_SOCKET" || strings.EqualFold(k, "http_proxy") ||
			strings.EqualFold(k, "https_proxy") {
			continue
		}
		env = append(env, e)
	}
	cmd := exec.Command(os.Args[0], "-test.run=^$")
	cmd.Env = append(env, runVar+"="+name+","+peer+","+client)
	cmd.Stdout, cmd.Stderr = os.Stderr, os.Stderr
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	defer func() { cmd.Process.Kill(); cmd.Wait() }()

	ready := false
	for i := 0; i < 300 && !ready; i++ {
		if code, _ := get(t, "http://"+client+"/health"); code == 200 {
			ready = true
		} else {
			time.Sleep(100 * time.Millisecond)
		}
	}
	if !ready {
		t.Fatal("the member's client port never answered /health with 200")
	}
	t.Logf("member %s: peer %s, client %s, ready", name, peer, client)

	for _, l := range []struct{ what, addr string }{{"peer", peer}, {"client", client}} {
		for _, p := range []string{"/debug/requests", "/debug/events", "/debug/pprof/"} {
			code, _ := get(t, "http://"+l.addr+p)
			t.Logf("%s %s: %d", l.what, p, code)
			if code != 404 {
				t.Errorf("%s port %s: status %d, want 404", l.what, p, code)
			}
		}
	}
	if code, _ := get(t, "http://"+peer+"/debug/vars"); code != 404 {
		t.Errorf("peer port /debug/vars: status %d, want 404", code)
	} else {
		t.Logf("peer /debug/vars: 404")
	}
	code, body := get(t, "http://"+client+"/debug/vars")
	t.Logf("client /debug/vars: %d (%d bytes)", code, len(body))
	if code != 200 || !strings.Contains(body, `"cmdline"`) || !strings.Contains(body, `"memstats"`) {
		t.Errorf("client port /debug/vars: status %d, want etcd's own answer (200, with cmdline and memstats)", code)
	}
}
