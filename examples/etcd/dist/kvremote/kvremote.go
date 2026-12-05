// Package kvremote is the etcd-dist kv workload on Remote (notes/etcd-dist-plan.md, §2 and D8;
// examples/lib/remote, whose counter instance it follows): an orchestrator machine and one machine
// per client.
//
//   - The orchestrator (Orch) is remote.Run of txnlin's model, generator and history check: client
//     c's operations are calls to client machine c (remote.Do: a write gets one attempt and is an
//     unknown outcome, Output{Err: true}, if it gets no answer; a read up to remote.ReadTries).
//   - Client machine c (Node) is remote.ServeClient whose operation is txnwork.Call through its own
//     clientv3 client of the cluster (txnlin's call without prophecies: the orchestrator's Do makes
//     the prophecy).
//
// An operation whose call fails at the client machine (an etcd error) answers Output{Err: true}
// too: the far side's unknown outcome, which txnlin's model takes as a pending write (it may take
// effect later, at most once, or never) and a failed read as nothing. etcd's deterministic
// refusals (a flagged put of a missing key, a transaction writing a key twice) answer
// Output{Fail: ...}, an outcome as definite as a reply.
package kvremote

import (
	"time"

	"github.com/anishathalye/porcupine"

	clientv3 "go.etcd.io/etcd/client/v3"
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
	e.Str(c.Key)
	e.Str(c.Val)
	e.I64(c.Num)
}

func decCmp(d *enc.Dec) txnwork.Cmp {
	var c txnwork.Cmp
	c.Kind = d.Int()
	c.Key = d.Str()
	c.Val = d.Str()
	c.Num = d.I64()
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

func encNode(e *enc.Enc, n txnwork.Node) {
	e.Int(n.NCmps)
	encCmp(e, n.Cmp0)
	e.Int(n.NThen)
	encTOp(e, n.Then0)
	encTOp(e, n.Then1)
	e.Int(n.NElse)
	encTOp(e, n.Else0)
}

func decNode(d *enc.Dec) txnwork.Node {
	var n txnwork.Node
	n.NCmps = d.Int()
	n.Cmp0 = decCmp(d)
	n.NThen = d.Int()
	n.Then0 = decTOp(d)
	n.Then1 = decTOp(d)
	n.NElse = d.Int()
	n.Else0 = decTOp(d)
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

func encKV(e *enc.Enc, kv txnwork.KV) {
	e.Str(kv.Key)
	encVR(e, kv.R)
}

func decKV(d *enc.Dec) txnwork.KV {
	var kv txnwork.KV
	kv.Key = d.Str()
	kv.R = decVR(d)
	return kv
}

func encTRes(e *enc.Enc, r txnwork.TRes) {
	e.Int(r.Kind)
	e.Bool(r.Found)
	encVR(e, r.R)
	e.I64(r.N)
	e.Bool(r.Ok)
	e.Int(r.NKVs)
	encKV(e, r.KV0)
	encKV(e, r.KV1)
	encKV(e, r.KV2)
	e.I64(r.Count)
	e.Bool(r.More)
}

func decTRes(d *enc.Dec) txnwork.TRes {
	var r txnwork.TRes
	r.Kind = d.Int()
	r.Found = d.Bool()
	r.R = decVR(d)
	r.N = d.I64()
	r.Ok = d.Bool()
	r.NKVs = d.Int()
	r.KV0 = decKV(d)
	r.KV1 = decKV(d)
	r.KV2 = decKV(d)
	r.Count = d.I64()
	r.More = d.Bool()
	return r
}

// EncInput is in's encoding: every field, in order.
func EncInput(in txnwork.Input) []byte {
	e := &enc.Enc{}
	e.Int(in.Kind)
	e.Str(in.Key)
	e.Str(in.Val)
	e.Int(in.NCmps)
	encCmp(e, in.Cmp0)
	e.Int(in.NThen)
	encTOp(e, in.Then0)
	encTOp(e, in.Then1)
	encTOp(e, in.Then2)
	e.Int(in.NElse)
	encTOp(e, in.Else0)
	e.Str(in.End)
	e.Int(in.Ign)
	encROpt(e, in.Opt)
	encNode(e, in.Sub0)
	encNode(e, in.Sub1)
	return e.B
}

// DecInput decodes EncInput's encoding.
func DecInput(b []byte) (txnwork.Input, bool) {
	d := enc.NewDec(b)
	var in txnwork.Input
	in.Kind = d.Int()
	in.Key = d.Str()
	in.Val = d.Str()
	in.NCmps = d.Int()
	in.Cmp0 = decCmp(d)
	in.NThen = d.Int()
	in.Then0 = decTOp(d)
	in.Then1 = decTOp(d)
	in.Then2 = decTOp(d)
	in.NElse = d.Int()
	in.Else0 = decTOp(d)
	in.End = d.Str()
	in.Ign = d.Int()
	in.Opt = decROpt(d)
	in.Sub0 = decNode(d)
	in.Sub1 = decNode(d)
	return in, d.Done()
}

// EncOutput is o's encoding: every field, in order.
func EncOutput(o txnwork.Output) []byte {
	e := &enc.Enc{}
	e.Bool(o.Err)
	e.Int(o.Fail)
	e.I64(o.Rev)
	e.Bool(o.Found)
	encVR(e, o.R)
	e.I64(o.N)
	e.Bool(o.Ok)
	e.Int(o.NRes)
	encTRes(e, o.Res0)
	encTRes(e, o.Res1)
	encTRes(e, o.Res2)
	encTRes(e, o.Res3)
	encTRes(e, o.Res4)
	encTRes(e, o.Res5)
	encTRes(e, o.Res6)
	e.Int(o.NKVs)
	encKV(e, o.KV0)
	encKV(e, o.KV1)
	encKV(e, o.KV2)
	e.I64(o.Count)
	e.Bool(o.More)
	return e.B
}

// DecOutput decodes EncOutput's encoding.
func DecOutput(b []byte) (txnwork.Output, bool) {
	d := enc.NewDec(b)
	var o txnwork.Output
	o.Err = d.Bool()
	o.Fail = d.Int()
	o.Rev = d.I64()
	o.Found = d.Bool()
	o.R = decVR(d)
	o.N = d.I64()
	o.Ok = d.Bool()
	o.NRes = d.Int()
	o.Res0 = decTRes(d)
	o.Res1 = decTRes(d)
	o.Res2 = decTRes(d)
	o.Res3 = decTRes(d)
	o.Res4 = decTRes(d)
	o.Res5 = decTRes(d)
	o.Res6 = decTRes(d)
	o.NKVs = d.Int()
	o.KV0 = decKV(d)
	o.KV1 = decKV(d)
	o.KV2 = decKV(d)
	o.Count = d.I64()
	o.More = d.Bool()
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
