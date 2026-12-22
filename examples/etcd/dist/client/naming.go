package client

import (
	"context"
	"net/url"
	"strconv"
	"sync"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/naming/endpoints"
	"go.etcd.io/etcd/client/v3/naming/resolver"
	gresolver "google.golang.org/grpc/resolver"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The naming workload (Lean: Workload.naming): the endpoints of one service, namingTarget, registered
// and removed through client/v3/naming's endpoints.Manager, and read back in its three ways: List, the
// Manager's watch channel, and the gRPC resolver of client/v3/naming/resolver, built as grpc builds it but
// reporting to a namingConn, which records what the resolver would tell grpc. This workload is the only
// writer of the service's keys. A failed update has an unknown outcome: it may be applied later, or never.
const (
	namingTarget = "nm/svc"
	namingRounds = 20
	namingTries  = 10 // how often the last registration is tried
)

// A namingOp is an update the workload sent: the changes it makes, all at once, and whether it returned
// without an error.
type namingOp struct {
	ups []*endpoints.UpdateWithOpts
	ok  bool
}

// namingAdd and namingDel are the registration and the removal of the endpoint addr, at the key the
// naming package's documentation gives it (service + "/" + addr).
func namingAdd(addr string) *endpoints.UpdateWithOpts {
	return endpoints.NewAddUpdateOpts(namingTarget+"/"+addr, endpoints.Endpoint{Addr: addr})
}
func namingDel(addr string) *endpoints.UpdateWithOpts {
	return endpoints.NewDeleteUpdateOpts(namingTarget + "/" + addr)
}

// namingConn is the resolver's view of a grpc.ClientConn: it records the addresses of every state the
// resolver reports (resolver.ClientConn's documentation asks other implementations to embed it).
type namingConn struct {
	gresolver.ClientConn
	mu     sync.Mutex
	states [][]string
}

func (c *namingConn) UpdateState(s gresolver.State) error {
	var addrs []string
	for _, ep := range s.Endpoints {
		for _, a := range ep.Addresses {
			addrs = append(addrs, a.Addr)
		}
	}
	c.mu.Lock()
	c.states = append(c.states, addrs)
	c.mu.Unlock()
	return nil
}

// RunNaming is the naming workload. With the watch channel and the resolver open before any
// registration, each round registers a new endpoint (AddEndpoint), then replaces it by another in one
// Update, then, every other round, removes that one (DeleteEndpoint), with a List after each update that
// returned; a failed update ends its round. A last endpoint is then registered, and the watch channel read
// until it reports it. The checks: the channel reported the updates as the service's history allows
// (namingHistory); every List returned the service's endpoints at some point of that history (List is a
// serializable read: it may be stale); and so did every state the resolver reported before the last
// endpoint, in the history's order.
func RunNaming(eps []string, ready func()) Result {
	cli, err := newClient(eps)
	if err != nil {
		return ended("naming: the client failed to connect")
	}
	defer cli.Close()
	em, err := endpoints.NewManager(cli, namingTarget)
	if err != nil {
		panic("dist naming: NewManager refused a client and a target")
	}
	wctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	wch, err := em.NewWatchChannel(wctx)
	if err != nil {
		return ended("naming: the watch channel failed to open")
	}
	b, err := resolver.NewBuilder(cli)
	if err != nil {
		return ended("naming: no resolver builder")
	}
	conn := &namingConn{}
	r, err := b.Build(gresolver.Target{URL: url.URL{Scheme: b.Scheme(), Path: "/" + namingTarget}}, conn,
		gresolver.BuildOptions{})
	if err != nil {
		return ended("naming: the resolver failed to build")
	}
	ready()

	ops, lists := namingWrites(cli, em)
	last := ops[len(ops)-1]
	if !last.ok {
		r.Close()
		return ended("naming: the last registration never returned")
	}
	t := time.AfterFunc(readTimeout, cancel)
	got, ok := namingCollect(wch, last.ups[0].Key)
	t.Stop()
	r.Close()
	if !ok {
		return ended("naming: the watch channel closed before it reported the last registration")
	}

	hist := namingHistory(got, ops)
	for _, l := range lists {
		var addrs []string
		for k, ep := range l {
			if k != namingTarget+"/"+ep.Addr || ep.Metadata != nil {
				panic("dist naming: List returned an endpoint that was never registered")
			}
			addrs = append(addrs, ep.Addr)
		}
		if namingFind(hist, 0, addrs) < 0 {
			panic("dist naming: List returned endpoints the service never had together")
		}
	}
	at, seen := 0, 0
	conn.mu.Lock()
	defer conn.mu.Unlock()
	for _, addrs := range conn.states {
		if namingHas(addrs, last.ups[0].Endpoint.Addr) {
			break
		}
		at = namingFind(hist, at, addrs)
		if at < 0 {
			panic("dist naming: the resolver reported endpoints the service never had together, or an older state")
		}
		seen++
	}
	return Result{Checked: true, Note: "updates " + strconv.Itoa(len(hist)-1) + " of " + strconv.Itoa(len(ops)) +
		", lists " + strconv.Itoa(len(lists)) + ", resolver states " + strconv.Itoa(seen)}
}

// namingWrites makes the workload's updates, in order, one at a time: every update sent (the last one a
// registration, tried under a new address each time until one returns), and what the Lists between them
// returned.
func namingWrites(cli *clientv3.Client, em endpoints.Manager) ([]namingOp, []endpoints.Key2EndpointMap) {
	var ops []namingOp
	var lists []endpoints.Key2EndpointMap
	do := func(ups ...*endpoints.UpdateWithOpts) bool {
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		defer cancel()
		var err error
		if len(ups) != 1 {
			err = em.Update(ctx, ups)
		} else if ups[0].Op == endpoints.Add {
			err = em.AddEndpoint(ctx, ups[0].Key, ups[0].Endpoint)
		} else {
			err = em.DeleteEndpoint(ctx, ups[0].Key)
		}
		ops = append(ops, namingOp{ups, err == nil})
		return err == nil
	}
	list := func() {
		ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		defer cancel()
		if l, err := em.List(ctx); err == nil {
			lists = append(lists, l)
		}
	}
	for i := 0; i < namingRounds; i++ {
		a, b := "a"+strconv.Itoa(i), "b"+strconv.Itoa(i)
		if !do(namingAdd(a)) {
			continue
		}
		list()
		if !do(namingDel(a), namingAdd(b)) {
			continue
		}
		list()
		if i%2 == 0 && do(namingDel(b)) {
			list()
		}
	}
	for i := 0; i < namingTries; i++ {
		if do(namingAdd("last" + strconv.Itoa(i))) {
			break
		}
	}
	return ops, lists
}

// namingCollect reads the watch channel until it reports the registration at key: the updates it
// reported, that one the last. It returns false if the channel closes first.
func namingCollect(wch endpoints.WatchChannel, key string) ([]*endpoints.Update, bool) {
	var got []*endpoints.Update
	for ups := range wch {
		for _, up := range ups {
			got = append(got, up)
			if up.Key == key {
				return got, true
			}
		}
	}
	return got, false
}

// namingHistory checks the updates the watch channel reported, got, against the updates sent, ops, and
// returns the service's endpoints (their addresses) at first (none) and after each reported update. It
// panics unless got is a sequence of updates of ops, each whole, unchanged and at most once, and each after
// every update that had returned before it was sent. So no successful update is missing (the last one of
// ops is the last one reported), and only an unknown outcome may be missing or late.
func namingHistory(got []*endpoints.Update, ops []namingOp) [][]string {
	hist := [][]string{nil}
	used := make([]bool, len(ops))
	for len(got) > 0 {
		i := 0
		for i < len(ops) && (used[i] || !namingSame(got, ops[i].ups)) {
			i++
		}
		if i == len(ops) {
			panic("dist naming: the watch channel reported an update that was not sent, or twice, or a part of one")
		}
		for j := 0; j < i; j++ {
			if ops[j].ok && !used[j] {
				panic("dist naming: the watch channel missed or reordered an update")
			}
		}
		used[i] = true
		var addrs []string
		for _, a := range hist[len(hist)-1] {
			if !namingRemoves(ops[i].ups, a) {
				addrs = append(addrs, a)
			}
		}
		for _, up := range ops[i].ups {
			if up.Op == endpoints.Add {
				addrs = append(addrs, up.Endpoint.Addr)
			}
		}
		hist = append(hist, addrs)
		got = got[len(ops[i].ups):]
	}
	return hist
}

// namingSame says whether the reported updates got start with those of the request ups.
func namingSame(got []*endpoints.Update, ups []*endpoints.UpdateWithOpts) bool {
	if len(got) < len(ups) {
		return false
	}
	for i, up := range ups {
		g := got[i]
		if g.Op != up.Op || g.Key != up.Key || g.Endpoint.Addr != up.Endpoint.Addr || g.Endpoint.Metadata != nil {
			return false
		}
	}
	return true
}

// namingRemoves says whether ups removes the endpoint addr.
func namingRemoves(ups []*endpoints.UpdateWithOpts, addr string) bool {
	for _, up := range ups {
		if up.Op == endpoints.Delete && up.Key == namingTarget+"/"+addr {
			return true
		}
	}
	return false
}

// namingFind is the first index of hist from i on whose endpoints are addrs, in any order; -1 if none.
func namingFind(hist [][]string, i int, addrs []string) int {
	for ; i < len(hist); i++ {
		same := len(hist[i]) == len(addrs)
		for _, a := range hist[i] {
			same = same && namingHas(addrs, a)
		}
		if same {
			return i
		}
	}
	return -1
}

func namingHas(addrs []string, a string) bool {
	for _, b := range addrs {
		if a == b {
			return true
		}
	}
	return false
}
