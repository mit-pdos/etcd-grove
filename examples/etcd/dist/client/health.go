package client

import (
	"context"
	"net/http"
	"net/url"
	"os"
	"strconv"
	"sync"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/transport"
	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The health workload (Lean: Workload.health): the members' health endpoints (etcdhttp/health.go), asked
// over HTTP without query parameters (no ?serializable=true, no ?exclude=...). It writes no key, so it runs beside every
// workload but the ones that run alone. It relies on what an answer can promise:
//
//   - A healthy answer (200) of an endpoint that makes a linearizable read (/health, /readyz,
//     /readyz/linearizable_read) says that the member completed a quorum read between the request and the
//     answer: it had then applied every write acknowledged before the request, and it never serves an older
//     state to a client again, a restart after a crash included (the member serves clients only once it is
//     ready). So a serializable read at that member after the answer, which the member answers from its own
//     state with no quorum, is at a revision no older than any read before the request.
//   - An endpoint that reads the member's own state only (/livez, and /readyz's serializable_read,
//     data_corruption and non_learner) never answers unhealthy (503): a serializable read of a running member
//     does not fail, no member raises a CORRUPT alarm (maint's property), and the deployment has no learner.
//     Except that a member that may stop gracefully (deployment.Stops) may, once stopped, still answer 503 to
//     the endpoints that read the store (/livez, and the two serializable_read).
//
// What an answer does not promise, and is not checked: that the member still has a leader or a quorum when the
// answer arrives; that a write will succeed (no endpoint proposes one); anything about another member; and, of
// /livez, that the member's state is recent. An unhealthy quorum check is always allowed (no leader, a cut, a
// timeout, a NOSPACE alarm), and so is every status but 200 and 503 (net/http's server answers some requests
// itself). The bodies are not read.

// healthFreshPaths, healthReadPaths and healthPaths: the first healthFreshPaths of healthPath's healthPaths endpoints make a
// linearizable read, the first healthReadPaths some read of the store, which fails once the member has stopped.
const (
	healthFreshPaths = 3
	healthReadPaths  = 6
	healthPaths      = 8
)

// healthPath is the k-th endpoint asked.
func healthPath(k int) string {
	switch k {
	case 0:
		return "/health"
	case 1:
		return "/readyz"
	case 2:
		return "/readyz/linearizable_read"
	case 3:
		return "/livez"
	case 4:
		return "/livez/serializable_read"
	case 5:
		return "/readyz/serializable_read"
	case 6:
		return "/readyz/data_corruption"
	}
	return "/readyz/non_learner"
}

// healthCount is what the checks saw, for the Result's note: healthy quorum checks followed by a read of the
// member, and answers of the local checks.
type healthCount struct {
	mu    sync.Mutex
	fresh int
	local int
}

// proxyEnvSet says whether the environment names an HTTP proxy (server.proxyEnvSet's code): net/http would
// send the requests to it.
func proxyEnvSet() bool {
	return os.Getenv("HTTP_PROXY") != "" || os.Getenv("http_proxy") != "" ||
		os.Getenv("HTTPS_PROXY") != "" || os.Getenv("https_proxy") != ""
}

// RunHealth is the health workload: loops concurrent loops of rounds rounds each against the members' client
// endpoints eps and health addresses heps; stops says which members may stop gracefully (all in the same order).
func RunHealth(eps []string, heps []string, stops []bool, loops int, rounds int) Result {
	if len(heps) != len(eps) || len(stops) != len(eps) {
		return ended("health: not one health address and stop flag per member")
	}
	if proxyEnvSet() {
		return ended("health: an HTTP proxy is set")
	}
	clis := make([]*clientv3.Client, len(eps))
	for i, ep := range eps {
		cli, err := newClient([]string{ep})
		if err != nil {
			return ended("health: a member's client failed to connect")
		}
		clis[i] = cli
		defer cli.Close()
	}
	tr, err := transport.NewTimeoutTransport(transport.TLSInfo{}, time.Second, etcdstart.RequestTimeout, etcdstart.RequestTimeout)
	if err != nil {
		return ended("health: no HTTP transport")
	}
	cnt := &healthCount{}
	var wg sync.WaitGroup
	for l := 0; l < loops; l++ {
		wg.Add(1)
		go func() {
			for r := 0; r < rounds; r++ {
				healthRound(clis, heps, stops, tr, cnt)
			}
			wg.Done()
		}()
	}
	wg.Wait()
	cnt.mu.Lock()
	note := "fresh after healthy " + strconv.Itoa(cnt.fresh) + ", local checks " + strconv.Itoa(cnt.local)
	cnt.mu.Unlock()
	return Result{Checked: true, Note: note}
}

// healthRound is one round: a random endpoint of a random member.
func healthRound(clis []*clientv3.Client, heps []string, stops []bool, tr *http.Transport, cnt *healthCount) {
	i := pickInt(len(clis))
	k := pickInt(healthPaths)
	if k < healthFreshPaths {
		freshCheck(clis[pickInt(len(clis))], clis[i], heps[i], healthPath(k), tr, cnt)
	} else {
		localCheck(heps[i], healthPath(k), stops[i] && k < healthReadPaths, tr, cnt)
	}
}

// freshCheck: a member whose quorum check (path at its health address hep) is healthy has caught up. The
// store's revision is read through reader, any member's client (linearizable), then the member is asked; if it is
// healthy, a serializable read through its own client is at least at that revision.
func freshCheck(reader *clientv3.Client, member *clientv3.Client, hep string, path string, tr *http.Transport, cnt *healthCount) {
	before, ok := revision(reader)
	if !ok {
		return
	}
	st, ok := healthGet(tr, hep, path)
	if !ok || st != http.StatusOK {
		return
	}
	after, ok := revision(member, clientv3.WithSerializable())
	if !ok {
		return
	}
	if after < before {
		panic("dist health: a member that answered healthy to a quorum check serves an older state than one read before")
	}
	cnt.mu.Lock()
	cnt.fresh++
	cnt.mu.Unlock()
}

// localCheck: a check of the member's own state (path at its health address hep) is never unhealthy,
// unless it may fail because the member has stopped (mayStop).
func localCheck(hep string, path string, mayStop bool, tr *http.Transport, cnt *healthCount) {
	st, ok := healthGet(tr, hep, path)
	if !ok {
		return
	}
	if st == http.StatusServiceUnavailable && !mayStop {
		panic("dist health: a running member answered unhealthy to a check of its own state")
	}
	cnt.mu.Lock()
	cnt.local++
	cnt.mu.Unlock()
}

// revision is the store's revision that a read of an unused key through cli with the options opts reports;
// ok is false if the read failed.
func revision(cli *clientv3.Client, opts ...clientv3.OpOption) (rev int64, ok bool) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Get(ctx, "health", opts...)
	cancel()
	if err != nil {
		return 0, false
	}
	return resp.Header.Revision, true
}

// healthGet asks the endpoint path at the address hep, in one round trip (a redirect is not followed), and
// returns the answer's status; ok is false if there was no answer.
func healthGet(tr *http.Transport, hep string, path string) (status int, ok bool) {
	u := url.URL{Scheme: "http", Host: hep, Path: path}
	req, err := http.NewRequest(http.MethodGet, u.String(), nil)
	if err != nil {
		return 0, false
	}
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	resp, err := tr.RoundTrip(req.WithContext(ctx))
	if err != nil {
		return 0, false
	}
	resp.Body.Close()
	return resp.StatusCode, true
}
