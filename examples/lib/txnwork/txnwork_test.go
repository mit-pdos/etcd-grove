package txnwork

import (
	"testing"

	"github.com/anishathalye/porcupine"
)

func op(client int, call, ret int64, in Input, out Output) porcupine.Operation {
	return porcupine.Operation{ClientId: client, Input: in, Call: call, Output: out, Return: ret}
}

// seq is a sequential history: each operation returns before the next is called.
func seq(ios ...any) []porcupine.Operation {
	ops := []porcupine.Operation{}
	for i := 0; i+1 < len(ios); i += 2 {
		t := int64(len(ops) * 2)
		ops = append(ops, op(0, t, t+1, ios[i].(Input), ios[i+1].(Output)))
	}
	return ops
}

func get(k string) Input     { return Input{Kind: KGet, Key: k} }
func putI(k, v string) Input { return Input{Kind: KPut, Key: k, Val: v} }
func del(k string) Input     { return Input{Kind: KDel, Key: k} }
func found(rev int64, v string, mod, ver, create int64) Output {
	return Output{Rev: rev, Found: true, R: VR{Val: v, Mod: mod, Ver: ver, Create: create}}
}

func accepts(t *testing.T, name string, ops []porcupine.Operation) {
	t.Helper()
	if !porcupine.CheckOperations(Model(), ops) {
		t.Errorf("%s: rejected", name)
	}
}

func rejects(t *testing.T, name string, ops []porcupine.Operation) {
	t.Helper()
	if porcupine.CheckOperations(Model(), ops) {
		t.Errorf("%s: accepted", name)
	}
}

// TestModel checks the model on histories robustness's model accepts or rejects.
func TestModel(t *testing.T) {
	accepts(t, "put, get with revisions", seq(
		putI("k0", "a"), Output{Rev: 2},
		get("k0"), found(2, "a", 2, 1, 2),
		putI("k0", "b"), Output{Rev: 3},
		get("k0"), found(3, "b", 3, 2, 2)))
	rejects(t, "a get with the wrong version", seq(
		putI("k0", "a"), Output{Rev: 2},
		get("k0"), found(2, "a", 2, 2, 2)))
	rejects(t, "a revision going backwards", seq(
		putI("k0", "a"), Output{Rev: 2},
		get("k1"), Output{Rev: 1}))
	accepts(t, "a delete of a missing key keeps the revision", seq(
		del("k0"), Output{Rev: 1, N: 0}))
	rejects(t, "a delete of a missing key counting one", seq(
		del("k0"), Output{Rev: 2, N: 1}))
	rejects(t, "a lost delete", seq(
		putI("k0", "a"), Output{Rev: 2},
		del("k0"), Output{Rev: 3, N: 1},
		get("k0"), found(3, "a", 2, 1, 2)))
	accepts(t, "a deleted key's version restarts", seq(
		putI("k0", "a"), Output{Rev: 2},
		del("k0"), Output{Rev: 3, N: 1},
		putI("k0", "b"), Output{Rev: 4},
		get("k0"), found(4, "b", 4, 1, 4)))
	cas := func(v string) Input {
		return mkTxn([]Cmp{{Kind: CValue, Key: "k0", Val: v}},
			[]TOp{{Kind: TPut, Key: "k0", Val: "z"}}, []TOp{{Kind: TGet, Key: "k0"}})
	}
	accepts(t, "a compare-and-set that matches", seq(
		putI("k0", "a"), Output{Rev: 2},
		cas("a"), withRes(Output{Rev: 3, Ok: true}, []TRes{{Kind: TPut}}),
		get("k0"), found(3, "z", 3, 2, 2)))
	accepts(t, "a compare-and-set that does not match", seq(
		putI("k0", "a"), Output{Rev: 2},
		cas("b"), withRes(Output{Rev: 2, Ok: false}, []TRes{{Kind: TGet, Found: true, R: VR{"a", 2, 1, 2}}})))
	rejects(t, "a transaction run in the wrong branch", seq(
		putI("k0", "a"), Output{Rev: 2},
		cas("b"), withRes(Output{Rev: 3, Ok: true}, []TRes{{Kind: TPut}})))
	multi := mkTxn(nil, []TOp{{Kind: TPut, Key: "k0", Val: "a"}, {Kind: TGet, Key: "k0"},
		{Kind: TDel, Key: "k1"}}, nil)
	accepts(t, "a transaction's get sees its own put, one revision", seq(
		multi, withRes(Output{Rev: 2, Ok: true}, []TRes{{Kind: TPut},
			{Kind: TGet, Found: true, R: VR{"a", 2, 1, 2}}, {Kind: TDel, N: 0}})))
	rejects(t, "a transaction's get missing its own put", seq(
		multi, withRes(Output{Rev: 2, Ok: true}, []TRes{{Kind: TPut},
			{Kind: TGet, Found: false}, {Kind: TDel, N: 0}})))
	accepts(t, "a list", seq(
		putI("k1", "b"), Output{Rev: 2},
		putI("k0", "a"), Output{Rev: 3},
		Input{Kind: KList}, withKVs(Output{Rev: 3}, []KV{{"k0", VR{"a", 3, 1, 3}}, {"k1", VR{"b", 2, 1, 2}}})))
	// failed writes
	accepts(t, "a failed put taking effect late", []porcupine.Operation{
		op(0, 0, 1, putI("k0", "a"), Output{Err: true}),
		op(1, 2, 3, get("k0"), Output{Rev: 1}),
		op(1, 4, 5, get("k0"), found(2, "a", 2, 1, 2)),
	})
	accepts(t, "a failed put never taking effect", []porcupine.Operation{
		op(0, 0, 1, putI("k0", "a"), Output{Err: true}),
		op(1, 2, 3, get("k0"), Output{Rev: 1}),
	})
	rejects(t, "a failed put taking effect twice", []porcupine.Operation{
		op(0, 0, 1, putI("k0", "a"), Output{Err: true}),
		op(1, 2, 3, get("k0"), found(2, "a", 2, 1, 2)),
		op(1, 4, 5, get("k0"), found(3, "a", 3, 2, 2)),
	})
	accepts(t, "a failed read constrains nothing", []porcupine.Operation{
		op(0, 0, 1, get("k0"), Output{Err: true}),
		op(0, 2, 3, Input{Kind: KList}, Output{Err: true}),
	})
}

// mkTxn is the transaction of at most MaxCmps comparisons, MaxThen then- and MaxElse
// else-operations (any beyond are dropped).
func mkTxn(cmps []Cmp, then []TOp, els []TOp) Input {
	in := Input{Kind: KTxn}
	if len(cmps) > 0 {
		in.NCmps = 1
		in.Cmp0 = cmps[0]
	}
	if len(then) > 0 {
		in.Then0 = then[0]
		in.NThen = 1
	}
	if len(then) > 1 {
		in.Then1 = then[1]
		in.NThen = 2
	}
	if len(then) > 2 {
		in.Then2 = then[2]
		in.NThen = 3
	}
	if len(els) > 0 {
		in.Else0 = els[0]
		in.NElse = 1
	}
	return in
}

// TestModelExt checks the model on the requests beyond robustness's: flagged puts, ranged deletes,
// ranges with options, writing a key twice, nested transactions.
func TestModelExt(t *testing.T) {
	ign := func(k string, f int) Input { return Input{Kind: KPut, Key: k, Ign: f} }
	vr := func(v string, mod, ver, cr int64) VR { return VR{Val: v, Mod: mod, Ver: ver, Create: cr} }
	notFound := Output{Fail: FKeyNotFound}
	dup := Output{Fail: FDupKey}
	accepts(t, "IgnoreValue of a missing key is refused", seq(
		ign("k0", IgnValue), notFound,
		get("k0"), Output{Rev: 1}))
	rejects(t, "IgnoreValue of a missing key applied", seq(
		ign("k0", IgnValue), Output{Rev: 2}))
	accepts(t, "IgnoreValue keeps the value, bumps the version", seq(
		putI("k0", "a"), Output{Rev: 2},
		ign("k0", IgnValue), Output{Rev: 3},
		get("k0"), Output{Rev: 3, Found: true, R: vr("a", 3, 2, 2)}))
	accepts(t, "IgnoreLease is a put of an existing key", seq(
		ign("k0", IgnLease), notFound,
		putI("k0", "a"), Output{Rev: 2},
		Input{Kind: KPut, Key: "k0", Val: "b", Ign: IgnLease}, Output{Rev: 3},
		get("k0"), Output{Rev: 3, Found: true, R: vr("b", 3, 2, 2)}))
	accepts(t, "a delete from a key counts what it deleted", seq(
		putI("k0", "a"), Output{Rev: 2},
		putI("k1", "a"), Output{Rev: 3},
		putI("k2", "a"), Output{Rev: 4},
		Input{Kind: KDel, Key: "k1", End: FromKey}, Output{Rev: 5, N: 2},
		Input{Kind: KList}, withKVs(Output{Rev: 5}, []KV{{"k0", vr("a", 2, 1, 2)}})))
	accepts(t, "a delete of [k0, k2)", seq(
		putI("k0", "a"), Output{Rev: 2},
		putI("k2", "a"), Output{Rev: 3},
		Input{Kind: KDel, Key: "k0", End: "k2"}, Output{Rev: 4, N: 1}))
	// three keys: k0 version 2, k1 and k2 version 1
	setup := []any{putI("k0", "a"), Output{Rev: 2}, putI("k1", "c"), Output{Rev: 3},
		putI("k2", "b"), Output{Rev: 4}, putI("k0", "a"), Output{Rev: 5}}
	k0, k1, k2 := KV{"k0", vr("a", 5, 2, 2)}, KV{"k1", vr("c", 3, 1, 3)}, KV{"k2", vr("b", 4, 1, 4)}
	rng := func(o ROpt) Input { return Input{Kind: KRange, Key: listFrom, End: listTo, Opt: o} }
	ranged := func(cnt int64, more bool, kvs ...KV) Output {
		return withKVs(Output{Rev: 5, Count: cnt, More: more}, kvs)
	}
	with := func(in Input, out Output) []porcupine.Operation {
		return seq(append(append([]any{}, setup...), in, out)...)
	}
	accepts(t, "a range by version descending, limit 1", with(
		rng(ROpt{Target: SortVersion, Order: OrderDescend, Limit: 1}), ranged(3, true, k0)))
	accepts(t, "a range by version ascending: ties in key order", with(
		rng(ROpt{Target: SortVersion, Order: OrderAscend}), ranged(3, false, k1, k2, k0)))
	accepts(t, "a range by version ascending: ties in another order", with(
		rng(ROpt{Target: SortVersion, Order: OrderAscend}), ranged(3, false, k2, k1, k0)))
	accepts(t, "a range by version ascending, limit 1: either tie", with(
		rng(ROpt{Target: SortVersion, Order: OrderAscend, Limit: 1}), ranged(3, true, k2)))
	rejects(t, "a range by version ascending, limit 1: not the least", with(
		rng(ROpt{Target: SortVersion, Order: OrderAscend, Limit: 1}), ranged(3, true, k0)))
	rejects(t, "a range by value in key order", with(
		rng(ROpt{Target: SortValue, Order: OrderAscend}), ranged(3, false, k0, k1, k2)))
	accepts(t, "a range by value with no order is ascending", with(
		rng(ROpt{Target: SortValue}), ranged(3, false, k0, k2, k1)))
	accepts(t, "a keys-only range by create revision descending, limit 2", with(
		rng(ROpt{Target: SortCreate, Order: OrderDescend, Limit: 2, KeysOnly: true}),
		ranged(3, true, KV{"k2", vr("", 4, 1, 4)}, KV{"k1", vr("", 3, 1, 3)})))
	rejects(t, "a keys-only range with a value", with(
		rng(ROpt{KeysOnly: true, Limit: 1}), ranged(3, true, k0)))
	rejects(t, "a range with the wrong count", with(
		rng(ROpt{Limit: 1}), ranged(1, true, k0)))
	// writing a key twice
	accepts(t, "a delete then a put of a key is refused", seq(
		mkTxn(nil, []TOp{{Kind: TDel, Key: "k0"}, {Kind: TPut, Key: "k0", Val: "a"}}, nil), dup))
	accepts(t, "a delete from a key then a flagged put of a later key is refused", seq(
		putI("k1", "a"), Output{Rev: 2},
		mkTxn(nil, []TOp{{Kind: TDel, Key: "k0", End: FromKey}, {Kind: TPut, Key: "k1", Ign: IgnValue}}, nil), dup))
	accepts(t, "two puts of a key are refused", seq(
		mkTxn(nil, []TOp{{Kind: TPut, Key: "k0", Val: "a"}, {Kind: TPut, Key: "k0", Val: "b"}}, nil), dup))
	accepts(t, "two deletes of a key are not", seq(
		mkTxn(nil, []TOp{{Kind: TDel, Key: "k0"}, {Kind: TDel, Key: "k0", End: FromKey}}, nil),
		withRes(Output{Rev: 1, Ok: true}, []TRes{{Kind: TDel}, {Kind: TDel}})))
	accepts(t, "a put in each top branch is not", seq(
		mkTxn(nil, []TOp{{Kind: TPut, Key: "k0", Val: "a"}}, []TOp{{Kind: TPut, Key: "k0", Val: "b"}}),
		withRes(Output{Rev: 2, Ok: true}, []TRes{{Kind: TPut}})))
	// nested: a put of k0 in each branch of Sub0 (allowed), its parent deleting k1
	nested := Input{Kind: KTxn, NThen: 2, Then0: TOp{Kind: TDel, Key: "k1"}, Then1: TOp{Kind: TTxn, Sub: 0},
		Sub0: Node{NCmps: 1, Cmp0: Cmp{Kind: CCreate, Key: "k1", Num: 2}, NThen: 2,
			Then0: TOp{Kind: TPut, Key: "k0", Val: "x"}, Then1: TOp{Kind: TTxn, Sub: 1},
			NElse: 1, Else0: TOp{Kind: TPut, Key: "k0", Val: "y"}}}
	accepts(t, "a nested transaction: comparisons on the store before, results in order", seq(
		putI("k1", "a"), Output{Rev: 2},
		nested, withRes(Output{Rev: 3, Ok: true}, []TRes{{Kind: TDel, N: 1}, {Kind: TTxn, Ok: true},
			{Kind: TPut}, {Kind: TTxn, Ok: true}}),
		get("k0"), Output{Rev: 3, Found: true, R: vr("x", 3, 1, 3)}))
	nestedDup := nested
	nestedDup.Sub0.Else0 = TOp{Kind: TPut, Key: "k1", Val: "y"}
	accepts(t, "a nested put of a key its parent deletes is refused", seq(nestedDup, dup))
}
