/-
Lean-first (no Rocq counterpart).

# txnwork: the model's vocabulary (kv scw, 2026-12-05)

What `Model.spec` and the helpers' specs are stated in:

- `boxIn x`, `boxOut y`, `boxSt sl`: a Go `Input`, `Output`, `state` boxed (`any(x)`);
- the Go values of the model's records, read-only (an `Input`'s slices are its own and never
  written, `txnwork.go`'s `Input`; the model's configurations share them): `nodeOwn n m`,
  `inOwn x m` (an `Input` holds the `InM` `m`: its scalar fields, its slices' elements, its nested
  transactions'), `tresOwn`, `outOwn`, `txOwn`, `wsetOwn`, `storeOwn`, `cfgOwn`;
- `stRepB n v S`: a Go state value (a boxed `state`, its slice and configurations read-only) whose
  configurations `gs` represent `S` (`GOk gs S`), each `Bounded n`;
- **the decoder**. An operation's values hold slices, so the model cannot read an operation from
  its values alone: as `k8s/etcd3/RealModel.lean`'s `decR`, the model is given a table `L` of
  operations' values with their model views, and decodes an operation as the first entry of `L`
  with its values (`decL L`); `ioOk` ties a decoded operation to the memory its values point to
  (`inOwn`, `outOwn`). `linkvtxnS L`, the model's `ModelSpec`: `tM (decL L)`, `rep k` = `stRepB
  (k + 1)` (a value made by `k` steps).
- `ansOf y`: an output's answer (`err` if `Err`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Steps
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.Defs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI Iris.ProgramLogic github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open github_com.anishathalye.porcupine (OpV)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- The input `x`, boxed (`any(x)`). -/
abbrev boxIn (x : Input) : GoInterface := interface.mkOk Input.ty #x

/-- The output `y`, boxed (`any(y)`). -/
abbrev boxOut (y : Output) : GoInterface := interface.mkOk Output.ty #y

/-- The state slice `sl`, boxed (`any(state(sl))`). -/
abbrev boxSt (sl : GoSlice) : GoInterface := interface.mkOk state.ty #sl

/-- A Go `Node` holds `m`, read-only. -/
def nodeOwn (n : Node) (m : NodeM) : IProp GF :=
  iprop(n.Cmps' ↦*□ m.cmps ∗ n.Then' ↦*□ m.thn ∗ n.Else' ↦*□ m.els)

instance nodeOwn_persistent (n : Node) (m : NodeM) : Persistent (nodeOwn (GF := GF) n m) := by
  unfold nodeOwn; infer_instance

/-- A Go `Input` holds `m`, read-only: its scalar fields, its slices', its nested transactions'. -/
def inOwn (x : Input) (m : InM) : IProp GF :=
  iprop(⌜x.Kind' = m.kind ∧ x.Key' = m.key ∧ x.Val' = m.val ∧ x.End' = m.end_ ∧ x.Ign' = m.ign ∧
      x.Opt' = m.opt ∧ x.Prev' = m.prev⌝ ∗
    x.Cmps' ↦*□ m.cmps ∗ x.Then' ↦*□ m.thn ∗ x.Else' ↦*□ m.els ∗
    ∃ ns : List Node, x.Subs' ↦*□ ns ∗ [∗list] n;nm ∈ ns;m.subs, nodeOwn n nm)

instance inOwn_persistent (x : Input) (m : InM) : Persistent (inOwn (GF := GF) x m) := by
  unfold inOwn; infer_instance

/-- A Go `TRes` holds `m`, read-only. -/
def tresOwn (r : TRes) (m : TResM) : IProp GF :=
  iprop(⌜r.Kind' = m.kind ∧ r.N' = m.n ∧ r.Ok' = m.ok ∧ r.Count' = m.count ∧ r.More' = m.more⌝ ∗
    r.KVs' ↦*□ m.kvs)

instance tresOwn_persistent (r : TRes) (m : TResM) : Persistent (tresOwn (GF := GF) r m) := by
  unfold tresOwn; infer_instance

/-- A Go `Output` holds `m`, read-only. -/
def outOwn (y : Output) (m : OutM) : IProp GF :=
  iprop(⌜y.Err' = m.err ∧ y.Fail' = m.fail ∧ y.Rev' = m.rev ∧ y.N' = m.n ∧ y.Ok' = m.ok ∧
      y.Count' = m.count ∧ y.More' = m.more⌝ ∗
    (∃ rs : List TRes, y.Res' ↦*□ rs ∗ [∗list] r;rm ∈ rs;m.res, tresOwn r rm) ∗ y.KVs' ↦*□ m.kvs ∗
    y.Prev' ↦*□ m.prev)

instance outOwn_persistent (y : Output) (m : OutM) : Persistent (outOwn (GF := GF) y m) := by
  unfold outOwn; infer_instance

/-- A Go `tx` holds `m`, read-only (its place as a signed integer: `-1`, the top, or a node's
index or after; `nodeTx` indexes the nodes after it, so a place below `-1` would let it index
below `0`). -/
def txOwn (t : tx) (m : TxM) : IProp GF :=
  iprop(t.cmps' ↦*□ m.cmps ∗ t.then' ↦*□ m.thn ∗ t.els' ↦*□ m.els ∗ ⌜sint.Z t.idx' = m.idx ∧ -1 ≤ m.idx⌝)

instance txOwn_persistent (t : tx) (m : TxM) : Persistent (txOwn (GF := GF) t m) := by
  unfold txOwn; infer_instance

/-- A Go `wset` holds `m`, read-only. -/
def wsetOwn (w : wset) (m : WSetM) : IProp GF :=
  iprop(w.puts' ↦*□ m.puts ∗ w.delKeys' ↦*□ m.delKeys ∗ w.delEnds' ↦*□ m.delEnds)

instance wsetOwn_persistent (w : wset) (m : WSetM) : Persistent (wsetOwn (GF := GF) w m) := by
  unfold wsetOwn; infer_instance

/-- A Go store holds `g`, read-only. -/
def storeOwn (s : store) (g : GSt) : IProp GF := iprop(s.kvs' ↦*□ g.kvs ∗ ⌜s.rev' = g.rev⌝)

instance storeOwn_persistent (s : store) (g : GSt) : Persistent (storeOwn (GF := GF) s g) := by
  unfold storeOwn; infer_instance

omit package_sem in
/-- An entry's fields, read-only. -/
theorem entry_fields_disc (l : Loc) (v : entry) :
    (l ↦□ v : IProp GF) ⊢ l.[entry, go!"key"] ↦□ v.key' ∗ l.[entry, go!"r"] ↦□ v.r' := by
  iintro #H
  icases (AccessStrict.access_strict (A := l.[entry, go!"key"] ↦□ v.key')
      (A' := l.[entry, go!"key"] ↦□ v.key') (P := l ↦□ v)) $$ H with ⟨H1, -⟩
  icases (AccessStrict.access_strict (A := l.[entry, go!"r"] ↦□ v.r')
      (A' := l.[entry, go!"r"] ↦□ v.r') (P := l ↦□ v)) $$ H with ⟨H2, -⟩
  isplitl [H1]
  · iexact H1
  · iexact H2

/-- A Go configuration holds `g`, read-only: its store, its pending inputs. -/
def cfgOwn (c : mcfg) (g : GCfg) : IProp GF :=
  iprop(storeOwn c.st' g.st ∗ ∃ xs : List Input, c.pend' ↦*□ xs ∗ [∗list] x;m ∈ xs;g.pend, inOwn x m)

instance cfgOwn_persistent (c : mcfg) (g : GCfg) : Persistent (cfgOwn (GF := GF) c g) := by
  unfold cfgOwn; infer_instance

/-- A Go state value represents `S`, its configurations `Bounded n` (see the file header). -/
def stRepB (n : Nat) (v : GoInterface) (S : linkv.PSet GSt InM) : IProp GF :=
  iprop(∃ (sl : GoSlice) (cs : List mcfg) (gs : List GCfg),
    ⌜v = boxSt sl ∧ GOk gs S ∧ ∀ g ∈ gs, Bounded n g⌝ ∗ sl ↦*□ cs ∗
      [∗list] c;g ∈ cs;gs, cfgOwn c g)

instance stRepB_persistent (n : Nat) (v : GoInterface) (S : linkv.PSet GSt InM) :
    Persistent (stRepB (GF := GF) n v S) := by
  unfold stRepB; infer_instance

/-- An output's answer: a failed call's (`Err`), or the output. -/
def ansOf (y : OutM) : linkv.Ans OutM := if y.err then .err else .ok y

/-- **The decoder** (see the file header): the view of the first entry of `L` with these values. -/
def decL (L : List (OpV × (InM × OutM))) (io : OpV) : Option (InM × linkv.Ans OutM) :=
  (L.find? fun e => decide (e.1 = io)).map fun e => (e.2.1, ansOf e.2.2)

/-- **The model's specification** (see the file header). -/
def linkvtxnS (L : List (OpV × (InM × OutM))) :
    github_com.anishathalye.porcupine.ModelSpec GF (linkv.PSet GSt InM) where
  M := tM (decL L)
  rep k := stRepB (k + 1)
  ioOk i o := iprop(∃ (x : Input) (y : Output) (xm : InM) (ym : OutM),
    ⌜i = boxIn x ∧ o = boxOut y ∧ (L.find? fun e => decide (e.1 = (i, o))).map Prod.snd = some (xm, ym) ∧
      WorkIn xm⌝ ∗ inOwn x xm ∗ outOwn y ym)
  ioOk_pers _ _ := by infer_instance

/-- **`Apply`'s input** (`lintest`'s `inOk`): a boxed `Input` holding an input `Gen` may return
(`GenIn`). -/
def genInOk (i : GoInterface) : IProp GF :=
  iprop(∃ (x : Input) (m : InM), ⌜i = boxIn x ∧ GenIn m⌝ ∗ inOwn x m)

instance genInOk_persistent (i : GoInterface) : Persistent (genInOk (GF := GF) i) := by
  unfold genInOk; infer_instance

/-- A random number source's contract (`primitive.RandomUint64`'s): it returns some word. -/
def rndSpec (f : GoFunc) : IProp GF :=
  iprop({{ True }} (App (Val #f) (Val #())) {{ (n : w64), RET #n; True }})

end defs

end etcd_txnlin
end EtcdGrove
end Perennial
