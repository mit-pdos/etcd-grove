// Package kvremote is the etcd-dist kv workload on Remote (notes/etcd-dist-plan.md, §2 and D8;
// examples/lib/remote, whose counter instance it follows): an orchestrator machine and one machine
// per client.
//
//   - The orchestrator (Orch) is remote.Run of txnlin's model, generator and history check: client
//     c's operations are calls to client machine c (remote.Do: a write gets one attempt and is an
//     unknown outcome, Output{Err: true}, if it gets no answer; a read up to remote.ReadTries).
//   - Client machine c (Node) is remote.ServeClient whose operation is txnwork.Call through its own
//     clientv3 client of the cluster (txnlin's call without prophecies: the orchestrator's Do makes
//     the prophecy). The kv workload's client machines are NodeNS: Node with the client's KV seen
//     through etcd's namespace wrapper (client/v3/namespace), so that txnlin's keys land under
//     Namespace in the cluster (etcd-grove#100), and that inside etcd's ordering wrapper
//     (client/v3/ordering), which panics (OrderViolation) if a get or transaction answers at a
//     revision below one the client machine has already seen (etcd-grove#101, item 8).
//
// An operation whose call fails at the client machine (an etcd error) answers Output{Err: true}
// too: the far side's unknown outcome, which txnlin's model takes as a pending write (it may take
// effect later, at most once, or never) and a failed read as nothing. etcd's deterministic
// refusals (a flagged put of a missing key, a transaction writing a key twice) answer
// Output{Fail: ...}, an outcome as definite as a reply.
//
// The cache workload's writers are client machines of this package too (Node; their Puts made by
// the cache workload's orchestrator, examples/etcd/dist/client's RunCache, with remote.Do and Codec).
package kvremote

import (
	"time"

	"github.com/anishathalye/porcupine"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/namespace"
	"go.etcd.io/etcd/client/v3/ordering"
	"go.uber.org/zap"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/enc"
	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
	"github.com/mit-pdos/etcd-grove/examples/lib/txnwork"
)

// Attempt bounds one attempt of a call from the orchestrator to a client machine: longer than a
// client machine's operation (txnlin's calls give up after etcdstart.RequestTimeout), so that an
// attempt fails only on the network's faults.
const Attempt = etcdstart.RequestTimeout + 5*time.Second

func encCmp(e *enc.Enc, c txnwork.Cmp) {
	e.Int(c.Kind)
	e.Int(c.Result)
	e.Str(c.Key)
	e.Str(c.Val)
	e.I64(c.Num)
	e.Str(c.End)
}

func decCmp(d *enc.Dec) txnwork.Cmp {
	var c txnwork.Cmp
	c.Kind = d.Int()
	c.Result = d.Int()
	c.Key = d.Str()
	c.Val = d.Str()
	c.Num = d.I64()
	c.End = d.Str()
	return c
}

func encROpt(e *enc.Enc, o txnwork.ROpt) {
	e.Int(o.Target)
	e.Int(o.Order)
	e.I64(o.Limit)
	e.Bool(o.KeysOnly)
}

func decROpt(d *enc.Dec) txnwork.ROpt {
	var o txnwork.ROpt
	o.Target = d.Int()
	o.Order = d.Int()
	o.Limit = d.I64()
	o.KeysOnly = d.Bool()
	return o
}

func encTOp(e *enc.Enc, o txnwork.TOp) {
	e.Int(o.Kind)
	e.Str(o.Key)
	e.Str(o.Val)
	e.Str(o.End)
	e.Int(o.Ign)
	encROpt(e, o.Opt)
	e.Int(o.Sub)
}

func decTOp(d *enc.Dec) txnwork.TOp {
	var o txnwork.TOp
	o.Kind = d.Int()
	o.Key = d.Str()
	o.Val = d.Str()
	o.End = d.Str()
	o.Ign = d.Int()
	o.Opt = decROpt(d)
	o.Sub = d.Int()
	return o
}

// decLen reads a slice's length: at most the bytes left (every element takes at least one), so
// that a bad length fails instead of allocating.
func decLen(d *enc.Dec) int {
	n := d.Int()
	if n < 0 || n > len(d.B) {
		d.Ok = false
		return 0
	}
	return n
}

func encCmps(e *enc.Enc, cs []txnwork.Cmp) {
	e.Int(len(cs))
	for _, c := range cs {
		encCmp(e, c)
	}
}

func decCmps(d *enc.Dec) []txnwork.Cmp {
	n := decLen(d)
	out := make([]txnwork.Cmp, 0, n)
	for i := 0; i < n && d.Ok; i++ {
		out = append(out, decCmp(d))
	}
	return out
}

func encTOps(e *enc.Enc, os []txnwork.TOp) {
	e.Int(len(os))
	for _, o := range os {
		encTOp(e, o)
	}
}

func decTOps(d *enc.Dec) []txnwork.TOp {
	n := decLen(d)
	out := make([]txnwork.TOp, 0, n)
	for i := 0; i < n && d.Ok; i++ {
		out = append(out, decTOp(d))
	}
	return out
}

func encNode(e *enc.Enc, n txnwork.Node) {
	encCmps(e, n.Cmps)
	encTOps(e, n.Then)
	encTOps(e, n.Else)
}

func decNode(d *enc.Dec) txnwork.Node {
	var n txnwork.Node
	n.Cmps = decCmps(d)
	n.Then = decTOps(d)
	n.Else = decTOps(d)
	return n
}

func encVR(e *enc.Enc, r txnwork.VR) {
	e.Str(r.Val)
	e.I64(r.Mod)
	e.I64(r.Ver)
	e.I64(r.Create)
}

func decVR(d *enc.Dec) txnwork.VR {
	var r txnwork.VR
	r.Val = d.Str()
	r.Mod = d.I64()
	r.Ver = d.I64()
	r.Create = d.I64()
	return r
}

func encKVs(e *enc.Enc, kvs []txnwork.KV) {
	e.Int(len(kvs))
	for _, kv := range kvs {
		e.Str(kv.Key)
		encVR(e, kv.R)
	}
}

func decKVs(d *enc.Dec) []txnwork.KV {
	n := decLen(d)
	out := make([]txnwork.KV, 0, n)
	for i := 0; i < n && d.Ok; i++ {
		var kv txnwork.KV
		kv.Key = d.Str()
		kv.R = decVR(d)
		out = append(out, kv)
	}
	return out
}

func encTRes(e *enc.Enc, r txnwork.TRes) {
	e.Int(r.Kind)
	e.I64(r.N)
	e.Bool(r.Ok)
	encKVs(e, r.KVs)
	e.I64(r.Count)
	e.Bool(r.More)
}

func decTRes(d *enc.Dec) txnwork.TRes {
	var r txnwork.TRes
	r.Kind = d.Int()
	r.N = d.I64()
	r.Ok = d.Bool()
	r.KVs = decKVs(d)
	r.Count = d.I64()
	r.More = d.Bool()
	return r
}

// EncInput is in's encoding: every field, in order (a slice as its length, then its elements).
func EncInput(in txnwork.Input) []byte {
	e := &enc.Enc{}
	e.Int(in.Kind)
	e.Str(in.Key)
	e.Str(in.Val)
	e.Str(in.End)
	e.Int(in.Ign)
	encROpt(e, in.Opt)
	encCmps(e, in.Cmps)
	encTOps(e, in.Then)
	encTOps(e, in.Else)
	e.Int(len(in.Subs))
	for _, n := range in.Subs {
		encNode(e, n)
	}
	e.Bool(in.Prev)
	return e.B
}

// DecInput decodes EncInput's encoding (into new slices).
func DecInput(b []byte) (txnwork.Input, bool) {
	d := enc.NewDec(b)
	var in txnwork.Input
	in.Kind = d.Int()
	in.Key = d.Str()
	in.Val = d.Str()
	in.End = d.Str()
	in.Ign = d.Int()
	in.Opt = decROpt(d)
	in.Cmps = decCmps(d)
	in.Then = decTOps(d)
	in.Else = decTOps(d)
	n := decLen(d)
	in.Subs = make([]txnwork.Node, 0, n)
	for i := 0; i < n && d.Ok; i++ {
		in.Subs = append(in.Subs, decNode(d))
	}
	in.Prev = d.Bool()
	return in, d.Done()
}

// EncOutput is o's encoding: every field, in order.
func EncOutput(o txnwork.Output) []byte {
	e := &enc.Enc{}
	e.Bool(o.Err)
	e.Int(o.Fail)
	e.I64(o.Rev)
	e.I64(o.N)
	e.Bool(o.Ok)
	e.Int(len(o.Res))
	for _, r := range o.Res {
		encTRes(e, r)
	}
	encKVs(e, o.KVs)
	e.I64(o.Count)
	e.Bool(o.More)
	encKVs(e, o.Prev)
	return e.B
}

// DecOutput decodes EncOutput's encoding (into new slices).
func DecOutput(b []byte) (txnwork.Output, bool) {
	d := enc.NewDec(b)
	var o txnwork.Output
	o.Err = d.Bool()
	o.Fail = d.Int()
	o.Rev = d.I64()
	o.N = d.I64()
	o.Ok = d.Bool()
	n := decLen(d)
	o.Res = make([]txnwork.TRes, 0, n)
	for i := 0; i < n && d.Ok; i++ {
		o.Res = append(o.Res, decTRes(d))
	}
	o.KVs = decKVs(d)
	o.Count = d.I64()
	o.More = d.Bool()
	o.Prev = decKVs(d)
	return o, d.Done()
}

// Codec is txnlin's codec: inputs and outputs as above; a read is an input txnlin's model does not
// take as a write (txnwork.IsWrite); the unknown output is Output{Err: true}.
func Codec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte { return EncInput(in.(txnwork.Input)) },
		DecIn: func(b []byte) (any, bool) {
			in, ok := DecInput(b)
			return in, ok
		},
		EncOut: func(out any) []byte { return EncOutput(out.(txnwork.Output)) },
		DecOut: func(b []byte) (any, bool) {
			o, ok := DecOutput(b)
			return o, ok
		},
		IsRead:    func(in any) bool { return !txnwork.IsWrite(in.(txnwork.Input)) },
		Unknown:   func(in any) any { return txnwork.Output{Err: true} },
		IsUnknown: func(out any) bool { return out.(txnwork.Output).Err },
	}
}

// Orch is the orchestrator: len(nodes) clients of ops operations each, client c's made at the
// client machine at nodes[c], the history checked by porcupine against txnlin's model within
// timeout (none if timeout <= 0). Its verdict (the theorem: never Illegal).
func Orch(nodes []string, ops int, timeout time.Duration) porcupine.CheckResult {
	return remote.Run(txnwork.Model(), nodes, Codec(), txnwork.Gen, ops, Attempt, timeout)
}

// Node is client machine c's program, at addr: a clientv3 client of the endpoints eps (in the
// order the client prefers), each operation it is asked txnwork.Call through it. It never returns,
// except at once if its client fails to be made (no retry: the orchestrator's calls to it then go
// unanswered).
func Node(c int, addr string, eps []string) {
	cli, err := etcdstart.NewClients(eps, zap.NewNop())
	if err != nil {
		return
	}
	newClient := func(int) any { return cli }
	op := func(sys any, in any) any {
		return txnwork.Call(sys.(*clientv3.Client), in)
	}
	remote.ServeClient(c, addr, newClient, op, Codec(), Attempt)
}

// Namespace is the prefix under which the kv workload's keys land in the cluster: its client
// machines (NodeNS) see the cluster's keys under it, without it. NamespaceEnd is the end of the
// keys with it (clientv3.GetPrefixRangeEnd(Namespace): its last byte, '/', plus one).
const (
	Namespace    = "ns/"
	NamespaceEnd = "ns0"
)

// Namespaced is client machine c's view of kv: etcd's namespace wrapper of kv with the prefix
// Namespace, in one wrapper (c even) or as the wrapper "/" of the wrapper "ns" of kv (c odd: a
// wrapper's keys are the inner one's under its prefix, so both are the keys under Namespace; the
// two kinds of client in one history check that composing wrappers agrees with one).
func Namespaced(c int, kv clientv3.KV) clientv3.KV {
	if c%2 == 0 {
		return namespace.NewKV(kv, Namespace)
	}
	return namespace.NewKV(namespace.NewKV(kv, "ns"), "/")
}

// OrderViolation is the kv workload's ordering check (client/v3/ordering's OrderViolationFunc):
// the ordering wrapper calls it when a get or a transaction answers at a revision below the
// highest one its earlier answers had, and it panics. Every read of the workload is linearizable
// (txnwork sends no WithSerializable), and a client machine runs one operation at a time, so an
// answer's revision is at least that of every answer the client machine received before sending
// it: the call never happens.
func OrderViolation(op clientv3.Op, resp clientv3.OpResponse, prevRev int64) error {
	panic("dist kv: ordering violation: an answer's revision is below one already seen")
}

// Ordered is client machine c's view of kv with the ordering check: etcd's ordering wrapper,
// with OrderViolation, of Namespaced(c, kv). The ordering wrapper is the outer one: it checks Get
// and Txn's Commit, each made through its inner KV's Do, which the namespace wrapper prefixes (a
// namespace wrapper over it would call its Do, which it does not check, for gets).
func Ordered(c int, kv clientv3.KV) clientv3.KV {
	return ordering.NewKV(Namespaced(c, kv), OrderViolation)
}

// NodeNS is the kv workload's client machine c: Node, its client's KV replaced by Ordered's
// wrappers of it, as etcd documents the wrappers' use (client/v3/namespace/doc.go: cli.KV =
// namespace.NewKV(cli.KV, "my-prefix/"); client/v3/ordering/doc.go: cli.KV =
// ordering.NewKV(cli.KV, vf)) before any call.
func NodeNS(c int, addr string, eps []string) {
	cli, err := etcdstart.NewClients(eps, zap.NewNop())
	if err != nil {
		return
	}
	cli.KV = Ordered(c, cli.KV)
	newClient := func(int) any { return cli }
	op := func(sys any, in any) any {
		return txnwork.Call(sys.(*clientv3.Client), in)
	}
	remote.ServeClient(c, addr, newClient, op, Codec(), Attempt)
}
