/- The apply thread keeps the current journal position across normal
entries and across replay. Only guarded revocable deployments maintain it. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseTags

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics] [go_etcd_io.raft.v3.Assumptions]

def srvTag (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel) : IProp GF :=
  if E.lpRow.isSome then iprop(leaseTags.writer (mvcc.api.mvccLeases E.γ) r A ∗
    lease.lessorRdInv (mvcc.api.mvccLeases E.γ)) else iprop(True)

theorem srvTag_mono (E : apply.AEnv GF) (r : ReadNames) (A B : List EntryModel) (hp : A <+: B) :
    srvTag E r A ⊢ srvTag E r B := by
  unfold srvTag
  split
  · iintro ⟨Hw,Hrd⟩; iframe Hrd
    iapply leaseTags.writer_mono _ _ _ _ hp; iexact Hw
  · iintro H; iexact H

theorem srvTag_none (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel) (h : E.lpRow = none) :
    ⊢ srvTag E r A := by
  unfold srvTag; simp [h]; itrivial

theorem srvTag_split (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel) (ok : Prop) :
    srvTag E r A ⊢ (⌜ok⌝ -∗ srvTag E r A) ∗ (⌜¬ok⌝ -∗ srvTag E r A) := by
  iintro H
  by_cases h : ok
  · isplitl
    · iintro -; iexact H
    iintro %hn; contradiction
  isplitr
  · iintro %ho; contradiction
  iintro -; iexact H

variable [go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- When the physical write happens, join the journal writer with the backend post.
Otherwise the caller retains the writer. -/
theorem srvTag_plan (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel)
    (ok : Prop) (L : List w64) (Close : IProp GF → IProp GF) (Post : IProp GF)
    (hp : E.PrB = (fun _ _ => iprop(True)) → E.lpRow = none)
    (he : E.lpRow ≠ none → ok → ∀ id, id ∈ (kvLeases r.kv (r.raft.pre ++ A)).ids ↔ id ∈ L) :
    (⌜ok⌝ -∗ srvTag E r A) ∗ srvRLogLb r.raft A ∗ (⌜ok⌝ -∗ Close Post) ⊢
      apply.domainPlan E ok L Close iprop(Post ∗ srvTag E r A) := by
  unfold srvTag apply.domainPlan
  iintro ⟨Hw,#HA,Hc⟩
  by_cases h : E.lpRow = none
  · rw [ite_eq_right (by simp [h])]
    · iintro Hg
      iunfold apply.domainGate at Hg
      ihave Hd := Hg $$ %(Or.inl h)
      iexists none, Post
      simp only [lease.domainPost,Option.getD_none,lease.domainPre]
      iframe Hd Hc
      isplitr
      · ipureintro; exact .inl trivial
      iintro Hd; isplitl [Hd]
      · iunfold apply.domainGate; iintro -; iexact Hd
      iintro H; iframe H
  rw [ite_eq_left (Option.isSome_iff_ne_none.mpr h)]
  have hpr : E.PrB ≠ fun _ _ => iprop(True) := fun ht => h (hp ht)
  by_cases hok : ok
  · ihave Hw := Hw $$ %hok
    · icases Hw with ⟨Hw,#Hrd⟩
      iintro Hg
      iexists some (leaseTags.writer (GF := GF) (mvcc.api.mvccLeases E.γ) r A), Post
      simp only [lease.domainPre, ite_eq_left hok, lease.domainPost, Option.getD_some]
      iframe Hc
      isplitr
      · ipureintro; exact .inr hpr
      isplitl [Hw]
      · iapply leaseTags.write _ _ _ _ (he h hok); iframe Hw HA
      iintro Hw; iframe Hg
      iintro H; iframe H Hw Hrd
  · iintro Hg
    iexists some (iprop(True) : IProp GF), (iprop(False) : IProp GF)
    simp only [lease.domainPre, ite_eq_right hok, lease.domainPost, Option.getD_some]
    isplitr
    · ipureintro; exact .inr hpr
    isplitr
    · itrivial
    isplitr
    · iintro %ho; contradiction
    iintro -; iframe Hg; iintro %hf; contradiction

end Perennial.EtcdGrove
