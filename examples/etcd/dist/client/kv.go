package client

import (
	"context"

	"github.com/anishathalye/porcupine"

	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/kvremote"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The kv workload (txnlinfaultsN's Main minus its start and partitioner; Lean: Workload.kv): one
// client machine per client (kvremote.NodeNS, each with a clientv3 client of its own, its KV seen
// through etcd's namespace wrapper with the prefix kvremote.Namespace, inside etcd's ordering
// wrapper, kvremote.Ordered, which panics at the client machine if a get or a transaction answers
// at a revision below one that client machine has already seen) and this orchestrator
// (kvremote.Orch: remote.Run), each client running ops of txnlin's operations (gets, lists, puts,
// deletes, transactions and compare-and-sets of the keys k0000 to k1023) at its machine, the history
// checked by porcupine against txnlin's model, which starts from an empty store at revision 1
// (hence: the deployment's only workload writing keys) and lets a failed write take effect at any
// later time, or never (the error rule: an error at the client machine, or a call to it without an
// answer). Panics if porcupine finds the history illegal. Then the orchestrator reads the store
// through a client of its own without the wrapper (outsideNamespace) and panics if a key outside
// the namespace is there: the wrapper's keys are what landed in the cluster.

// RunKV runs the kv workload (see above) against the members' client endpoints eps with the client
// machines nodes (client c's at nodes[c], its clientv3 client of every endpoint, preferring
// eps[c mod k]); no set-up (ready at once). A
// client machine that is not listening yet is a call without an answer (no wait: the harness starts
// the orchestrator once its client machines listen). Porcupine's search has no timeout (0): the check
// always runs to its verdict, Ok or Illegal. The Unknown branch below is kept (porcupine returns
// Unknown only on a timeout, which a timeout of 0 never sets; the proof does not rely on that).
func RunKV(eps []string, nodes []string, ops int, ready func()) Result {
	ready()
	r := kvremote.Orch(nodes, ops, 0)
	if r == porcupine.Illegal {
		panic("dist kv: porcupine found the history not linearizable")
	}
	n, ok := outsideNamespace(eps)
	if ok && n != 0 {
		panic("dist kv: a key outside the namespace is in the store")
	}
	if r != porcupine.Ok {
		return ended("kv: porcupine timed out (Unknown)")
	}
	if !ok {
		return ended("kv: the read outside the namespace failed")
	}
	return checked()
}

// countRange is the number of keys in [key, end) (end "\x00": every key from key on) read through
// cli, with no wrapper (a linearizable read, within the request timeout), and whether it returned.
func countRange(cli *clientv3.Client, key string, end string) (int64, bool) {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	resp, err := cli.Get(ctx, key, clientv3.WithRange(end), clientv3.WithCountOnly())
	cancel()
	if err != nil {
		return 0, false
	}
	return resp.Count, true
}

// outsideNamespace is the number of keys of the store outside kv's namespace, [\x00, Namespace) and
// [NamespaceEnd, the end of the key space) (etcd stores no empty key), read through a client of the
// endpoints eps of its own, and whether both reads returned. The kv workload writes every key through
// the wrapper, and no other workload beside it writes keys (Lean: Compatible), so the store never
// has one there.
func outsideNamespace(eps []string) (int64, bool) {
	cli, err := newClient(eps)
	if err != nil {
		return 0, false
	}
	defer cli.Close()
	below, ok := countRange(cli, "\x00", kvremote.Namespace)
	if !ok {
		return 0, false
	}
	above, ok := countRange(cli, kvremote.NamespaceEnd, "\x00")
	if !ok {
		return 0, false
	}
	return below + above, true
}
