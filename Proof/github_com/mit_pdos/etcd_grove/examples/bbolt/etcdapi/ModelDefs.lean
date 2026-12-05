/-
Lean-first (no Rocq counterpart).

# etcdapi: the model's vocabulary (2026-12-05, W1 of `notes/bbolt-etcdapi-proof.md`)

`examples/bbolt/etcdapi/model.go` is bbolt's sequential specification as a porcupine model whose
operations are whole transactions (`modelFrom`). This file holds what the specs of its functions are
stated over.

## The pure model

- The state is bbolt's own `Data` (`Spec/go_etcd_io/bbolt/Data.lean`: the top-level buckets by name,
  each a `BktData`), so that the server's refinement compares a bbolt transaction's data with it
  directly; a bucket's entries in key order are `bktEnts` on both sides.
- `TxnA` (a transaction: `writable`, its operations, `commit`; Go's `Op` structs, whose fields are
  pure; `How` is left out, the model ignores it), `ResA` (an operation's result: the fields
  `sameResult` compares, so that `sameResult` is equality), `OutA` (an outcome: `known`, the results).
- `pairsA`/`dumpA`/`stateOfA`/`rangeA`/`upToA`/`fnv1a` are `pairs`/`dump`/`stateOf`/`rangeOf`/`upTo`/
  `hashString`, stated as what they compute (a range is a filter of the sorted entries, not Go's loop);
  `applyA`/`runTxnA` are `apply`/`runTxn` case for case.
- `bboltM' start` is the model over abstract operations `TxnA × OutA` (`stepA`: a transaction steps
  to `runTxnA`'s state when its outcome is unknown or its results are `runTxnA`'s);
  `bboltM dec start` is the same read through a decoder of porcupine's operations (`viaDec`,
  `LinTheory.lean`). Why a decoder: a boxed `Txn` holds a slice header, not its operations, so the
  abstract transaction is not a function of the Go value alone; but the checker's recorded slices are
  read-only (`↦*□`), so a decoder agreeing with every operation of a finished history exists
  (`decOfHist`, `decOfHist_agree`).

## Ownership

A state value is read-only once made (`stateRep l D`, persistent: the outer map `↦$□`, each bucket
map `↦$□`; buckets are shared between states). `stateOwn dq l D` is the same with the outer map at
`dq` (a fresh copy before it is persisted: `copyState`'s result). The results' nested slices
(`pairsOwn`, `dumpOwn`, `resOwn`, `resultsOwn`) and a transaction's operations (`txnOwn`) take a
fraction: fresh results are owned (`DFrac.own 1`), recorded ones read-only (`DFrac.discard`).
`etcdapiS dec start` is the model's `ModelSpec`: `rep` a boxed `state` with `stateRep`, `ioOk i o` a
boxed `Txn` and a boxed `Outcome` whose contents are what `dec` decodes (`ioRep`).

## No size bound needed

The Go functions build slices by `append` over a map's keys; Perennial's `append` takes no length
premise (`wp_slice_append`), and `len` of a map gives its bound itself (`wp_map_len_lt`), so no state
needs a size bound.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Base
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.LinTheory
public import Proof.github_com.anishathalye.porcupine.Defs
public import Spec.go_etcd_io.bbolt.Data

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open bbolt (Data BktData BoltEnt bktEnts)

/-! ## The Go types -/

section types
variable [GooseExts]

/-- Go's `etcdapi.Op`. -/
abbrev EOp := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Op
/-- Go's `etcdapi.Pair`. -/
abbrev EPair := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Pair'
/-- Go's `etcdapi.Bkt`. -/
abbrev EBkt := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Bkt
/-- Go's `etcdapi.Result`. -/
abbrev EResult := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Result
/-- Go's `etcdapi.Txn`. -/
abbrev ETxn := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn
/-- Go's `etcdapi.Outcome`. -/
abbrev EOutcome := github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Outcome

end types

/-! ## The constants -/

/-- The operation kinds (`opGet`, ..., `opDeleteBucket`: `iota` from 0). -/
def kGet : w8 := W8 0
def kRange : w8 := W8 1
def kUpTo : w8 := W8 2
def kForEach : w8 := W8 3
def kHash : w8 := W8 4
def kSnapshot : w8 := W8 5
def kPut : w8 := W8 6
def kDelete : w8 := W8 7
def kCreateBucket : w8 := W8 8
def kDeleteBucket : w8 := W8 9

/-- The result codes (`codeOK`, ..., `codeBad`). -/
def cOK : w8 := W8 0
def cNoBucket : w8 := W8 1
def cErr : w8 := W8 2
def cBad : w8 := W8 3

/-- `writes(k)`: operations of kind `k` write. -/
def writesA (k : w8) : Bool :=
  decide (k = kPut ∨ k = kDelete ∨ k = kCreateBucket ∨ k = kDeleteBucket)

/-! ## The pure model -/

/-- An operation's result (Go's `Result`, its slices as lists). -/
structure ResA where
  code : w8 := cOK
  found : Bool := false
  val : GoString := []
  pairs : List BoltEnt := []
  dump : List (GoString × List BoltEnt) := []
  deriving DecidableEq

/-- An outcome (Go's `Outcome`). -/
structure OutA where
  known : Bool
  results : List ResA

section pure
variable [GooseExts]

/-- A transaction (Go's `Txn`, its operations as a list; `How` left out). -/
structure TxnA where
  writable : Bool
  ops : List EOp
  commit : Bool

/-- `pairs(b)`: the entries in key order. -/
abbrev pairsA (b : BktData) : List BoltEnt := bktEnts b

/-- `dump(s)`: every bucket in name order, each with its entries in key order. -/
def dumpA (D : Data) : List (GoString × List BoltEnt) :=
  (D.toList.mergeSort (fun a b => !decide (go.GoStringLt b.1 a.1))).map fun p => (p.1, bktEnts p.2)

/-- A bucket of the entries `ps` (a later entry of a key wins). -/
def bktOfA (ps : List BoltEnt) : BktData := ps.foldl (fun m p => GMap.insert p.1 p.2 m) ∅

/-- `stateOf(bs)`: the state of the buckets `bs` (a later bucket of a name wins). -/
def stateOfA (d : List (GoString × List BoltEnt)) : Data :=
  d.foldl (fun s b => GMap.insert b.1 (bktOfA b.2) s) ∅

/-- `rangeOf(b, op)`: with no `End`, the entry of `Key` alone if there is one; else the entries from
`Key` (included) below `End`, the first `Limit` of them if `Limit` is not 0. -/
def rangeA (b : BktData) (op : EOp) : List BoltEnt :=
  if op.End' = [] then
    match b !! op.Key' with
    | some v => [(op.Key', v)]
    | none => []
  else
    let es := (bktEnts b).filter fun p =>
      decide (¬ go.GoStringLt p.1 op.Key' ∧ go.GoStringLt p.1 op.End')
    if op.Limit' = 0 then es else es.take op.Limit'.toNat

/-- `upTo(b, op)`: the entries up to `Key` (included) if `Key` is a key of `b`, else all. -/
def upToA (b : BktData) (op : EOp) : List BoltEnt :=
  if (b !! op.Key').isSome then (bktEnts b).filter fun p => decide (¬ go.GoStringLt op.Key' p.1)
  else bktEnts b

/-- `apply(s, writable, op)`: the state after `op` and its result. -/
def applyA (D : Data) (w : Bool) (op : EOp) : Data × ResA :=
  if (writesA op.Kind' = true ∧ w = false) ∨ (op.Kind' = kSnapshot ∧ w = true) then (D, { code := cBad })
  else if op.Kind' = kHash ∨ op.Kind' = kSnapshot then (D, { dump := dumpA D })
  else if op.Kind' = kCreateBucket then
    if (D !! op.Bucket').isSome then (D, {}) else (GMap.insert op.Bucket' ∅ D, {})
  else if op.Kind' = kDeleteBucket then
    if (D !! op.Bucket').isSome then (GMap.delete op.Bucket' D, { found := true }) else (D, {})
  else
    match D !! op.Bucket' with
    | none => (D, { code := cNoBucket })
    | some b =>
      if op.Kind' = kGet then (D, { found := (b !! op.Key').isSome, val := (b !! op.Key').getD [] })
      else if op.Kind' = kRange then (D, { pairs := rangeA b op })
      else if op.Kind' = kUpTo then (D, { pairs := upToA b op })
      else if op.Kind' = kForEach then (D, { pairs := bktEnts b })
      else if op.Kind' = kPut then (GMap.insert op.Bucket' (GMap.insert op.Key' op.Val' b) D, {})
      else if op.Kind' = kDelete then (GMap.insert op.Bucket' (GMap.delete op.Key' b) D, {})
      else (D, { code := cBad })

/-- The operations `ops` run in order from `D` (in a transaction writable or not): the state after
them and their results. -/
def runOpsA (D : Data) (w : Bool) : List EOp → Data × List ResA
  | [] => (D, [])
  | op :: ops =>
    let x := applyA D w op
    let y := runOpsA x.1 w ops
    (y.1, x.2 :: y.2)

/-- `runTxn(s, txn)`: the results of the operations, and the state after the transaction (`s` itself
unless it is writable and commits). -/
def runTxnA (D : Data) (t : TxnA) : Data × List ResA :=
  let r := runOpsA D t.writable t.ops
  (if t.writable = true ∧ t.commit = true then r.1 else D, r.2)

/-- The model's step on an abstract operation: allowed iff the outcome is unknown or its results are
the transaction's. -/
def stepA (D : Data) (a : TxnA × OutA) : Option Data :=
  if a.2.known = false ∨ a.2.results = (runTxnA D a.1).2 then some (runTxnA D a.1).1 else none

/-- The model over abstract operations, from `start`. -/
def bboltM' (start : Data) : SeqModel Data (TxnA × OutA) where
  init := start
  step := stepA

/-- A decoder of porcupine's operations. -/
abbrev Decoder := OpV → Option (TxnA × OutA)

/-- **The model** `modelFrom(start)` specifies, through the decoder `dec`. -/
def bboltM (dec : Decoder) (start : Data) : SeqModel Data OpV := viaDec dec (bboltM' start)

/-- An operation with an unknown outcome is always allowed. -/
theorem bboltM'_unknown (start : Data) (s : Data) (a : TxnA × OutA) (h : a.2.known = false) :
    ((bboltM' start).step s a).isSome := by
  show (stepA s a).isSome
  unfold stepA
  simp [h]

/-- **A logged history is linearizable against the abstract model** (`LinWitness.linearizable`). -/
theorem bboltM'_linearizable {start : Data} {h : List (Op (TxnA × OutA))} {L : List (Nat × Int)}
    (H : LinWitness (bboltM' start) (fun a => a.2.known) h L) : Linearizable (bboltM' start) h :=
  H.linearizable fun s a hk => bboltM'_unknown start s a hk

/-- `hashString(s)`: FNV-1a. -/
def fnv1a (s : GoString) : w64 :=
  s.foldl (fun h c => (h ^^^ BitVec.setWidth 64 c) * W64 1099511628211) (W64 14695981039346656037)

/-- A recorded history's operations as porcupine's pairs. -/
def opvOf (o : Operation) : OpV := (o.Input', o.Output')

/-- The decoder of a finished history `ops` whose operations are `abs` (`decOfList`). -/
def decOfHist (ops : List Operation) (abs : List (TxnA × OutA)) : Decoder :=
  decOfList ((ops.map opvOf).zip abs)

/-- `decOfHist` agrees with the history if equal operations have equal contents. -/
theorem decOfHist_agree (ops : List Operation) (abs : List (TxnA × OutA))
    (hcons : ∀ (j k : Nat) (o o' : Operation) (a a' : TxnA × OutA), ops[j]? = some o →
      ops[k]? = some o' → abs[j]? = some a → abs[k]? = some a' → opvOf o = opvOf o' → a = a')
    (k : Nat) (o : Operation) (a : TxnA × OutA) (ho : ops[k]? = some o) (ha : abs[k]? = some a) :
    decOfHist ops abs (opvOf o) = some a := by
  have hmem : ∀ p ∈ (ops.map opvOf).zip abs, ∃ (j : Nat) (o : Operation) (a : TxnA × OutA),
      ops[j]? = some o ∧ abs[j]? = some a ∧
      p = (opvOf o, a) := by
    intro p hp
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
    rw [List.getElem?_zip_eq_some] at hj
    obtain ⟨h1, h2⟩ := hj
    rw [List.getElem?_map] at h1
    cases hoj : ops[j]? with
    | none => rw [hoj] at h1; cases h1
    | some oj =>
      rw [hoj] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      exact ⟨j, oj, p.2, hoj, h2, Prod.ext h1.symm rfl⟩
  have := decOfList_spec ((ops.map opvOf).zip abs) (by
    intro p hp q hq hpq
    obtain ⟨j, o1, a1, h1, h1a, rfl⟩ := hmem p hp
    obtain ⟨j', o2, a2, h2, h2a, rfl⟩ := hmem q hq
    exact hcons j j' o1 o2 a1 a2 h1 h2 h1a h2a hpq) (opvOf o, a) (by
    apply List.mem_of_getElem? (i := k)
    rw [List.getElem?_zip_eq_some, List.getElem?_map, ho]
    exact ⟨rfl, ha⟩)
  exact this

end pure

/-! ## Boxing and ownership -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- The state map at `l`, boxed (`any(s)`). -/
abbrev boxSt (l : Loc) : GoInterface :=
  interface.mkOk github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.state.ty #l

/-- The transaction `x`, boxed. -/
abbrev boxTxn (x : ETxn) : GoInterface :=
  interface.mkOk github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.ty #x

/-- The outcome `y`, boxed. -/
abbrev boxOut (y : EOutcome) : GoInterface :=
  interface.mkOk github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Outcome.ty #y

/-- A Go `Pair`'s entry. -/
def entOf (p : EPair) : BoltEnt := (p.Key', p.Val')

/-- A `[]Pair` holding the entries `es`, at `dq`. -/
def pairsOwn (dq : DFrac) (sl : GoSlice) (es : List BoltEnt) : IProp GF :=
  iprop(∃ ps : List EPair, sl ↦*{dq} ps ∗ ⌜ps.map entOf = es⌝)

/-- A Go `Bkt` holding the bucket `e` (its name, its entries), at `dq`. -/
def bktOwn (dq : DFrac) (b : EBkt) (e : GoString × List BoltEnt) : IProp GF :=
  iprop(⌜b.Name' = e.1⌝ ∗ pairsOwn dq b.Pairs' e.2)

/-- A `[]Bkt` holding the buckets `d`, at `dq`. -/
def dumpOwn (dq : DFrac) (sl : GoSlice) (d : List (GoString × List BoltEnt)) : IProp GF :=
  iprop(∃ bs : List EBkt, sl ↦*{dq} bs ∗ [∗list] b;e ∈ bs;d, bktOwn dq b e)

/-- A Go `Result` holding `ra`, at `dq`. -/
def resOwn (dq : DFrac) (r : EResult) (ra : ResA) : IProp GF :=
  iprop(⌜r.Code' = ra.code ∧ r.Found' = ra.found ∧ r.Val' = ra.val⌝ ∗
    pairsOwn dq r.Pairs' ra.pairs ∗ dumpOwn dq r.Dump' ra.dump)

/-- A `[]Result` holding `rs`, at `dq`. -/
def resultsOwn (dq : DFrac) (sl : GoSlice) (rs : List ResA) : IProp GF :=
  iprop(∃ xs : List EResult, sl ↦*{dq} xs ∗ [∗list] r;ra ∈ xs;rs, resOwn dq r ra)

/-- A Go `Txn` holding `t`, at `dq`. -/
def txnOwn (dq : DFrac) (x : ETxn) (t : TxnA) : IProp GF :=
  iprop(x.Ops' ↦*{dq} t.ops ∗ ⌜x.Writable' = t.writable ∧ x.Commit' = t.commit⌝)

/-- A Go `Outcome` holding `out`, at `dq`. -/
def outOwn (dq : DFrac) (y : EOutcome) (out : OutA) : IProp GF :=
  iprop(⌜y.Known' = out.known⌝ ∗ resultsOwn dq y.Results' out.results)

/-- A state map at `l` holding `D`: the outer map at `dq`, each bucket map read-only. -/
def stateOwn (dq : DFrac) (l : Loc) (D : Data) : IProp GF :=
  iprop(∃ M : GMap GoString GoMap, l ↦${dq} M ∗ ⌜∀ n, (M !! n).isSome = (D !! n).isSome⌝ ∗
    □ ∀ (n : GoString) (ml : GoMap), ⌜M !! n = some ml⌝ → ∃ b, ⌜D !! n = some b⌝ ∗ ml ↦$□ b)

/-- **A state value** at `l` holding `D`, read-only for good. -/
abbrev stateRep (l : Loc) (D : Data) : IProp GF := stateOwn DFrac.discard l D

instance pairsOwn_persistent (sl : GoSlice) (es : List BoltEnt) :
    Persistent (pairsOwn (GF := GF) DFrac.discard sl es) := by unfold pairsOwn; infer_instance
instance bktOwn_persistent (b : EBkt) (e : GoString × List BoltEnt) :
    Persistent (bktOwn (GF := GF) DFrac.discard b e) := by unfold bktOwn; infer_instance
instance dumpOwn_persistent (sl : GoSlice) (d : List (GoString × List BoltEnt)) :
    Persistent (dumpOwn (GF := GF) DFrac.discard sl d) := by unfold dumpOwn; infer_instance
instance resOwn_persistent (r : EResult) (ra : ResA) :
    Persistent (resOwn (GF := GF) DFrac.discard r ra) := by unfold resOwn; infer_instance
instance resultsOwn_persistent (sl : GoSlice) (rs : List ResA) :
    Persistent (resultsOwn (GF := GF) DFrac.discard sl rs) := by unfold resultsOwn; infer_instance
instance txnOwn_persistent (x : ETxn) (t : TxnA) :
    Persistent (txnOwn (GF := GF) DFrac.discard x t) := by unfold txnOwn; infer_instance
instance outOwn_persistent (y : EOutcome) (out : OutA) :
    Persistent (outOwn (GF := GF) DFrac.discard y out) := by unfold outOwn; infer_instance
instance stateOwn_persistent (l : Loc) (D : Data) :
    Persistent (stateOwn (GF := GF) DFrac.discard l D) := by unfold stateOwn; infer_instance

/-- A model state value: a boxed state map holding `D`. -/
def repV (v : GoInterface) (D : Data) : IProp GF :=
  iprop(∃ l : Loc, ⌜v = boxSt l⌝ ∗ stateRep l D)

instance repV_persistent (v : GoInterface) (D : Data) : Persistent (repV (GF := GF) v D) := by
  unfold repV; infer_instance

/-- A recorded operation `(i, o)` holding `a`: a boxed `Txn` and a boxed `Outcome`, read-only. -/
def ioRep (i o : GoInterface) (a : TxnA × OutA) : IProp GF :=
  iprop(∃ (x : ETxn) (y : EOutcome), ⌜i = boxTxn x ∧ o = boxOut y⌝ ∗
    txnOwn DFrac.discard x a.1 ∗ outOwn DFrac.discard y a.2)

instance ioRep_persistent (i o : GoInterface) (a : TxnA × OutA) :
    Persistent (ioRep (GF := GF) i o a) := by unfold ioRep; infer_instance

/-- **The model's specification**, through the decoder `dec`, from `start` (see the file header). -/
def etcdapiS (dec : Decoder) (start : Data) : ModelSpec GF Data where
  M := bboltM dec start
  rep _ := repV
  ioOk i o := iprop(∃ a, ⌜dec (i, o) = some a⌝ ∗ ioRep i o a)
  ioOk_pers _ _ := by infer_instance


/-! ## Agreement: a finished history has a decoder -/

/-- Two values with a field's deterministic projection have equal projections. -/
theorem projEq {t : Tag} {f : GoInstruction} {a b : val} {ea eb : Expr}
    (ha : go.IsGoStepPureDetTagged t f a ea) (hb : go.IsGoStepPureDetTagged t f b eb)
    (h : a = b) : ea = eb := by
  have h1 := ha.isGoStep_det_internal.isGoStep_pure_det
  have h2 := hb.isGoStep_det_internal.isGoStep_pure_det
  subst h
  rw [h2] at h1
  exact cast (congrFun h1 eb) rfl

include sem package_sem in
theorem Txn_intoVal_inj : Function.Injective (intoVal (V := ETxn)) := by
  intro x y h
  have h : (#x : val) = #y := h
  have e1 := go.intoVal_inj (Expr.Val.inj (projEq
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.TypeAssumptions.get_Writable x)
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.TypeAssumptions.get_Writable y) h))
  have e2 := go.intoVal_inj (Expr.Val.inj (projEq
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.TypeAssumptions.get_Ops x)
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.TypeAssumptions.get_Ops y) h))
  have e3 := go.intoVal_inj (Expr.Val.inj (projEq
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.TypeAssumptions.get_Commit x)
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.TypeAssumptions.get_Commit y) h))
  have e4 := go.intoVal_inj (Expr.Val.inj (projEq
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.TypeAssumptions.get_How x)
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Txn.TypeAssumptions.get_How y) h))
  cases x; cases y; simp_all

include sem package_sem in
theorem Outcome_intoVal_inj : Function.Injective (intoVal (V := EOutcome)) := by
  intro x y h
  have h : (#x : val) = #y := h
  have e1 := go.intoVal_inj (Expr.Val.inj (projEq
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Outcome.TypeAssumptions.get_Known x)
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Outcome.TypeAssumptions.get_Known y) h))
  have e2 := go.intoVal_inj (Expr.Val.inj (projEq
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Outcome.TypeAssumptions.get_Results x)
    (github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Outcome.TypeAssumptions.get_Results y) h))
  cases x; cases y; simp_all

/-- Two `[∗list]`s over the same list, of a predicate determining its second argument, agree. -/
theorem bigSepL2_agree {A B : Type} {Φ : A → B → IProp GF}
    (hΦ : ∀ a b b', Φ a b ∗ Φ a b' ⊢ ⌜b = b'⌝) (xs : List A) (bs bs' : List B) :
    ([∗list] x;b ∈ xs;bs, Φ x b) ∗ ([∗list] x;b ∈ xs;bs', Φ x b) ⊢ ⌜bs = bs'⌝ := by
  induction xs generalizing bs bs' with
  | nil =>
    iintro ⟨H1, H2⟩
    ihave %h1 := BigSepL2.bigSepL2_length $$ H1
    ihave %h2 := BigSepL2.bigSepL2_length $$ H2
    ipureintro
    rw [List.eq_nil_of_length_eq_zero h1.symm, List.eq_nil_of_length_eq_zero h2.symm]
  | cons x t ih =>
    iintro ⟨H1, H2⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H1 with ⟨%b, %bt, %hb, Hx, Ht⟩
    icases BigSepL2.bigSepL2_cons_inv_left.1 $$ H2 with ⟨%b', %bt', %hb', Hx', Ht'⟩
    ihave %e1 := hΦ x b b' $$ [Hx Hx']
    · isplitl [Hx]
      · iexact Hx
      · iexact Hx'
    ihave %e2 := ih bt bt' $$ [Ht Ht']
    · isplitl [Ht]
      · iexact Ht
      · iexact Ht'
    ipureintro
    rw [hb, hb', e1, e2]

theorem pairsOwn_agree (dq dq' : DFrac) (sl : GoSlice) (es es' : List BoltEnt) :
    pairsOwn (GF := GF) dq sl es ∗ pairsOwn dq' sl es' ⊢ ⌜es = es'⌝ := by
  unfold pairsOwn
  iintro ⟨⟨%ps, Hp, %he⟩, ⟨%ps', Hp', %he'⟩⟩
  ihave %h := ownSlice_agree _ _ _ _ _ $$ Hp Hp'
  ipureintro
  rw [← he, ← he', h]

theorem bktOwn_agree (b : EBkt) (e e' : GoString × List BoltEnt) :
    bktOwn (GF := GF) DFrac.discard b e ∗ bktOwn DFrac.discard b e' ⊢ ⌜e = e'⌝ := by
  unfold bktOwn
  iintro ⟨⟨%hn, Hp⟩, ⟨%hn', Hp'⟩⟩
  ihave %h := pairsOwn_agree _ _ _ _ _ $$ [Hp Hp']
  · isplitl [Hp]
    · iexact Hp
    · iexact Hp'
  ipureintro
  exact Prod.ext (hn.symm.trans hn') h

theorem dumpOwn_agree (sl : GoSlice) (d d' : List (GoString × List BoltEnt)) :
    dumpOwn (GF := GF) DFrac.discard sl d ∗ dumpOwn DFrac.discard sl d' ⊢ ⌜d = d'⌝ := by
  unfold dumpOwn
  iintro ⟨⟨%bs, Hs, Hb⟩, ⟨%bs', Hs', Hb'⟩⟩
  ihave %h := ownSlice_agree _ _ _ _ _ $$ Hs Hs'
  subst h
  iapply bigSepL2_agree (Φ := fun b e => bktOwn (GF := GF) DFrac.discard b e) bktOwn_agree
  isplitl [Hb]
  · iexact Hb
  · iexact Hb'

theorem resOwn_agree (r : EResult) (ra ra' : ResA) :
    resOwn (GF := GF) DFrac.discard r ra ∗ resOwn DFrac.discard r ra' ⊢ ⌜ra = ra'⌝ := by
  unfold resOwn
  iintro ⟨⟨%hf, Hp, Hd⟩, ⟨%hf', Hp', Hd'⟩⟩
  ihave %h1 := pairsOwn_agree _ _ _ _ _ $$ [Hp Hp']
  · isplitl [Hp]
    · iexact Hp
    · iexact Hp'
  ihave %h2 := dumpOwn_agree _ _ _ $$ [Hd Hd']
  · isplitl [Hd]
    · iexact Hd
    · iexact Hd'
  ipureintro
  obtain ⟨c1, f1, v1⟩ := hf
  obtain ⟨c2, f2, v2⟩ := hf'
  cases ra; cases ra'
  simp only at *
  subst_vars
  rfl

theorem resultsOwn_agree (sl : GoSlice) (rs rs' : List ResA) :
    resultsOwn (GF := GF) DFrac.discard sl rs ∗ resultsOwn DFrac.discard sl rs' ⊢ ⌜rs = rs'⌝ := by
  unfold resultsOwn
  iintro ⟨⟨%xs, Hs, Hr⟩, ⟨%xs', Hs', Hr'⟩⟩
  ihave %h := ownSlice_agree _ _ _ _ _ $$ Hs Hs'
  subst h
  iapply bigSepL2_agree (Φ := fun r ra => resOwn (GF := GF) DFrac.discard r ra) resOwn_agree
  isplitl [Hr]
  · iexact Hr
  · iexact Hr'

/-- **A recorded operation's contents are determined by its Go values.** -/
theorem ioRep_agree (i o : GoInterface) (a a' : TxnA × OutA) :
    ioRep (GF := GF) i o a ∗ ioRep i o a' ⊢ ⌜a = a'⌝ := by
  unfold ioRep txnOwn outOwn
  iintro ⟨⟨%x, %y, %hxy, ⟨Ho, %hf⟩, ⟨%hk, Hr⟩⟩, ⟨%x', %y', %hxy', ⟨Ho', %hf'⟩, ⟨%hk', Hr'⟩⟩⟩
  have ex : x = x' := Txn_intoVal_inj (sem := sem) (package_sem := package_sem)
    (GoInterfaceOk.mk.inj (GoInterface.ok.inj (hxy.1.symm.trans hxy'.1))).2
  have ey : y = y' := Outcome_intoVal_inj (sem := sem) (package_sem := package_sem)
    (GoInterfaceOk.mk.inj (GoInterface.ok.inj (hxy.2.symm.trans hxy'.2))).2
  subst ex ey
  ihave %h1 := ownSlice_agree _ _ _ _ _ $$ Ho Ho'
  ihave %h2 := resultsOwn_agree _ _ _ $$ [Hr Hr']
  · isplitl [Hr]
    · iexact Hr
    · iexact Hr'
  ipureintro
  obtain ⟨t, out⟩ := a
  obtain ⟨t', out'⟩ := a'
  obtain ⟨tw, tops, tc⟩ := t
  obtain ⟨tw', tops', tc'⟩ := t'
  obtain ⟨ok, ors⟩ := out
  obtain ⟨ok', ors'⟩ := out'
  simp only at *
  obtain ⟨w1, c1⟩ := hf
  obtain ⟨w2, c2⟩ := hf'
  subst_vars
  rfl

/-- **The decoder of a finished history agrees with it** (`decOfHist_agree`, the consistency from
`ioRep_agree`). -/
theorem decOfHist_ok (ops : List Operation) (abs : List (TxnA × OutA)) :
    ([∗list] o;a ∈ ops;abs, ioRep (GF := GF) o.Input' o.Output' a) ⊢
      ⌜∀ (k : Nat) (o : Operation) (a : TxnA × OutA), ops[k]? = some o → abs[k]? = some a →
        decOfHist ops abs (opvOf o) = some a⌝ := by
  by_cases hc : ∀ (j k : Nat) (o o' : Operation) (a a' : TxnA × OutA), ops[j]? = some o →
      ops[k]? = some o' → abs[j]? = some a → abs[k]? = some a' → opvOf o = opvOf o' → a = a'
  · iintro _
    ipureintro
    exact decOfHist_agree ops abs hc
  · simp only [Classical.not_forall] at hc
    obtain ⟨j, k, o, o', a, a', h1, h2, h3, h4, he, hne⟩ := hc
    have hi : o.Input' = o'.Input' := congrArg Prod.fst he
    have ho : o.Output' = o'.Output' := congrArg Prod.snd he
    iintro #H
    ihave Ha := BigSepL2.bigSepL2_lookup (Φ := fun _ o a => ioRep (GF := GF) o.Input' o.Output' a)
      h1 h3 $$ H
    ihave Hb := BigSepL2.bigSepL2_lookup (Φ := fun _ o a => ioRep (GF := GF) o.Input' o.Output' a)
      h2 h4 $$ H
    ihave %e := ioRep_agree o.Input' o.Output' a a' $$ [Ha Hb]
    · isplitl [Ha]
      · iexact Ha
      · rw [hi, ho]; iexact Hb
    exact absurd e hne

end defs

end bbolt_etcdapi
end EtcdGrove
end Perennial
