/-
Lean-first (no Rocq counterpart).

# txnwork: the generator's state (kv scw, 2026-12-06)

What the specs of `gen`'s methods (`txnwork.go`: `upTo`, `key`, ..., `op`, `ops`, `node`) and
`genAny` are stated in:

- `pickSpec f`: `genFrom`'s `pick` (`rnd() % m`): for `m ≠ 0` (else Go panics), a number below `m`;
- `genOwn g bud ns`: the generator `g` (a `*gen`) with `Full()`'s sizes, its `pick`, the nested
  budget `bud` left, and the nested transactions `ns` so far (its `subs`, each held read-only);
- **`NB ns r b`**: the nested transaction `ns[r]` and those it references are within the budget
  `b` etcd's `checkTxnRequest` leaves them (`tooManyOps`: its count, the most of its comparisons and
  branches' operations, at most `b`; each nested one referenced after it, within `b` less its count):
  `NB_tooMany` turns it into `tooManyOpsL … = false`;
- **`Ext ns ns' rs bud bud' b`**: what generating some operations (their nested references `rs`)
  did to the forest: `ns'` extends `ns`; the new references (`rs`, and the new nodes' own) are
  distinct, each a new node, one per new node; the new nodes' sizes are what the budget lost
  (`bud - bud'`); each of `rs` within `b` (`NB`); the new nodes' comparisons and operations are
  `Gen`'s shapes (`cmpOkG`, `opOkG`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section pure
variable [GooseExts]

/-- `Full()`'s sizes. -/
abbrev fullSz : Sizes := ⟨W64 1024, W64 8, W64 128, W64 128, W64 1024, W64 64⟩

/-- A nested transaction's size: its comparisons and operations. -/
def nsize (n : NodeM) : Nat := n.cmps.length + n.thn.length + n.els.length

/-- A nested transaction's count (`opCount`). -/
def opcN (n : NodeM) : Nat := max (max n.cmps.length n.thn.length) n.els.length

/-- The nested references of some operations. -/
def refsOps (os : List TOp) : List Int :=
  (os.filter (fun op => decide (op.Kind' = W64 3))).map (fun op => sint.Z op.Sub')

/-- The nested references of some nested transactions' operations. -/
def refsOf (ns : List NodeM) : List Int := refsOps (ns.flatMap fun n => n.thn ++ n.els)

/-- **`ns[r]` within the budget `b`** (see the file header). -/
inductive NB (ns : List NodeM) : Int → Int → Prop
  | mk (r b : Int) (n : NodeM) (hr : 0 ≤ r) (hn : ns[r.toNat]? = some n) (hopc : (opcN n : Int) ≤ b)
      (hlt : ∀ op ∈ n.thn ++ n.els, op.Kind' = W64 3 → r < sint.Z op.Sub')
      (hk : ∀ op ∈ n.thn ++ n.els, op.Kind' = W64 3 → NB ns (sint.Z op.Sub') (b - opcN n)) : NB ns r b

/-- **What generating did to the forest** (see the file header). -/
structure Ext (ns ns' : List NodeM) (rs : List Int) (bud bud' b : Int) : Prop where
  pre : ns'.take ns.length = ns
  le : ns.length ≤ ns'.length
  nodup : (rs ++ refsOf (ns'.drop ns.length)).Nodup
  range : ∀ r ∈ rs ++ refsOf (ns'.drop ns.length), (ns.length : Int) ≤ r ∧ r < ns'.length
  count : (ns'.drop ns.length).length = (rs ++ refsOf (ns'.drop ns.length)).length
  size : (((ns'.drop ns.length).map nsize).sum : Int) + bud' = bud
  bud0 : 0 ≤ bud'
  nb : ∀ r ∈ rs, NB ns' r b
  shape : ∀ n ∈ ns'.drop ns.length, (∀ c ∈ n.cmps, cmpOkG c) ∧ ∀ op ∈ n.thn ++ n.els, opOkG op

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- `genFrom`'s `pick` (see the file header). -/
def pickSpec (f : GoFunc) : IProp GF :=
  iprop(∀ m : w64, {{ ⌜uint.Z m ≠ 0⌝ }} (App (Val #f) (Val #m)) {{ (r : w64), RET #r; ⌜uint.Z r < uint.Z m⌝ }})

instance pickSpec_persistent (f : GoFunc) : Persistent (pickSpec (GF := GF) f) := by
  unfold pickSpec; infer_instance

/-- **The generator** (see the file header). -/
def genOwn (g : Loc) (bud : Int) (ns : List NodeM) : IProp GF :=
  iprop(∃ (v : gen) (nodes : List Node), g ↦ v ∗ ⌜v.sz' = fullSz ∧ sint.Z v.budget' = bud⌝ ∗
    □ pickSpec v.pick' ∗ v.subs' ↦* nodes ∗ ownSliceCap Node v.subs' (DFrac.own 1) ∗
    [∗list] n;m ∈ nodes;ns, nodeOwn n m)

end defs

end etcd_txnlin
end EtcdGrove
end Perennial
