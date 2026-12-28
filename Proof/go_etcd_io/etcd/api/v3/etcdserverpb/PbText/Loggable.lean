/-
What the text of the two redacted messages of `raft_internal_stringer.go` reads (`loggablePutRequest`,
`loggableValueCompare`), with a bound on the text's length.
-/
module

public import Net.Proof.models_lab.pbtext.Defs
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **What the text of the `*loggablePutRequest` `l` reads, the text at most `k` bytes**: the struct and its key, read-only. -/
def loggablePutRequest.textRoK (l : Loc) (k : Nat) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (v : etcdserverpb.loggablePutRequest) (b : List w8), l ↦□ v ∗ v.Key' ↦*□ b ∗
    ⌜200 + 4 * b.length ≤ k⌝)

instance loggablePutRequest.textRoK_persistent (l : Loc) (k : Nat) :
    Persistent (loggablePutRequest.textRoK (GF := GF) l k) := by
  unfold loggablePutRequest.textRoK; infer_instance

/-- **What the text of the `*loggableValueCompare` `l` reads, the text at most `k` bytes**: the struct, its key and
its range end, read-only. -/
def loggableValueCompare.textRoK (l : Loc) (k : Nat) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ ∃ (v : etcdserverpb.loggableValueCompare) (b e : List w8), l ↦□ v ∗ v.Key' ↦*□ b ∗
    v.RangeEnd' ↦*□ e ∗ ⌜200 + 4 * b.length + 4 * e.length ≤ k⌝)

instance loggableValueCompare.textRoK_persistent (l : Loc) (k : Nat) :
    Persistent (loggableValueCompare.textRoK (GF := GF) l k) := by
  unfold loggableValueCompare.textRoK; infer_instance

/-- The text being built, `o`: owned with its capacity, at most `n` bytes. -/
def compactBuf (o : GoSlice) (n : Nat) : IProp GF :=
  iprop(∃ bs : List w8, o ↦* bs ∗ ownSliceCap w8 o (DFrac.own 1) ∗ ⌜bs.length ≤ n⌝)

theorem compactBuf_mono (o : GoSlice) {n m : Nat} (h : n ≤ m) : compactBuf (GF := GF) o n ⊢ compactBuf o m := by
  unfold compactBuf
  iintro ⟨%bs, Hbs, Hcap, %Hn⟩
  iexists bs
  iframe
  ipureintro; omega

end defs

end EtcdGrove
end Perennial
