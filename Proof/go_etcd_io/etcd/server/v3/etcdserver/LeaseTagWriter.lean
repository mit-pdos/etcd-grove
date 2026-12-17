/- The apply thread keeps the current journal position across normal
entries and across replay. Both raw and guarded revocable deployments maintain it. -/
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

def rawPermit (E : apply.AEnv GF) (r : ReadNames) : IProp GF :=
  match E.rawTag with
  | none => iprop(True)
  | some (δ,W) => iprop(⌜W = leaseTags.writer (mvcc.api.mvccLeases E.γ) r ∧ E.lm = .revocable⌝ ∗
      leaseTags.permit δ)

open Classical in
def srvTag (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel) : IProp GF :=
  if E.lpRow ≠ none ∨ E.rawTag ≠ none then
    iprop(leaseTags.writer (mvcc.api.mvccLeases E.γ) r A ∗
      lease.lessorRdInv (mvcc.api.mvccLeases E.γ) ∗ rawPermit E r)
  else iprop(True)

theorem srvTag_mono (E : apply.AEnv GF) (r : ReadNames) (A B : List EntryModel) (hp : A <+: B) :
    srvTag E r A ⊢ srvTag E r B := by
  unfold srvTag
  split
  · iintro ⟨Hw,Hrd⟩; iframe Hrd
    iapply leaseTags.writer_mono _ _ _ _ hp; iexact Hw
  · iintro H; iexact H

theorem srvTag_none (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel)
    (h : E.lpRow = none) (ht : E.rawTag = none := by rfl) :
    ⊢ srvTag E r A := by
  unfold srvTag; simp [h, ht]; itrivial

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

private theorem rawPermit_reset (E : apply.AEnv GF) (r : ReadNames) (T L : List w64) :
    rawPermit E r ∗ apply.domainGateAt E T ==∗ rawPermit E r ∗ apply.domainGateAt E L := by
  unfold rawPermit apply.domainGateAt
  cases E.rawTag with
  | none => iintro H; imodintro; iexact H
  | some p =>
    obtain ⟨δ,W⟩ := p
    iintro ⟨⟨%h,Hp⟩,Hg⟩
    imod leaseTags.reset δ W T L $$ [$Hp $Hg] with ⟨Hp,Hg⟩
    imodintro; isplitl [Hp]
    · isplitr
      · ipureintro; exact h
      iexact Hp
    iexact Hg

private theorem srvTag_step (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel)
    (T L : List w64) (h : E.lpRow ≠ none ∨ E.rawTag ≠ none)
    (he : ∀ id, id ∈ (kvLeases r.kv (r.raft.pre ++ A)).ids ↔ id ∈ L) :
    srvTag E r A ∗ apply.domainGateAt E T ∗ srvRLogLb r.raft A ⊢
      lease.domainStep (mvcc.api.mvccLeases E.γ) L ⊤ iprop(srvTag E r A ∗ apply.domainGateAt E L) := by
  simp only [srvTag,ite_eq_left h]
  iintro ⟨⟨Hw,#Hrd,Hp⟩,Hg,#HA⟩
  ihave Hstep := leaseTags.write _ _ _ _ he $$ [$Hw $HA]
  iunfold lease.domainStep at Hstep
  iunfold lease.domainStep
  iintro %lr %hs %σ %hσ #Hpin #Hhs Hd
  imod Hstep $$ %lr %hs %σ %hσ Hpin Hhs Hd with ⟨Hd,Hw⟩
  imod rawPermit_reset E r T L $$ [$Hp $Hg] with ⟨Hp,Hg⟩
  imodintro; iframe Hd Hw Hrd Hp Hg

/-- When the physical write happens, join the journal writer with the backend post.
Otherwise the caller retains the writer. -/
theorem srvTag_plan (E : apply.AEnv GF) (r : ReadNames) (A : List EntryModel)
    (T : List w64) (ok : Prop) (L : List w64) (Close : IProp GF → IProp GF) (Post : IProp GF)
    (he : (E.lpRow ≠ none ∨ E.rawTag ≠ none) → ok →
      ∀ id, id ∈ (kvLeases r.kv (r.raft.pre ++ A)).ids ↔ id ∈ L) :
    (⌜ok⌝ -∗ srvTag E r A) ∗ srvRLogLb r.raft A ∗ (⌜ok⌝ -∗ Close Post) ⊢
      apply.domainPlan E T ok L Close iprop(Post ∗ srvTag E r A) := by
  unfold apply.domainPlan
  iintro ⟨Hw,#HA,Hc⟩ Hg
  by_cases hok : ok
  rotate_left
  · iexists some (apply.domainGateAt E T), (iprop(False) : IProp GF)
    simp only [lease.domainPre, ite_eq_right hok, lease.domainPost, Option.getD_some]
    iframe Hg
    isplitr
    · iintro %ho; contradiction
    iintro Hg; iframe Hg; iintro %hf; contradiction
  by_cases h : E.lpRow ≠ none ∨ E.rawTag ≠ none
  · iexists some (iprop(srvTag E r A ∗ apply.domainGateAt E L) : IProp GF), Post
    simp only [lease.domainPre,ite_eq_left hok,lease.domainPost,Option.getD_some]
    iframe Hc
    isplitl [Hw Hg]
    · iapply srvTag_step E r A T L h (he h hok)
      iframe Hg HA; iapply Hw; ipureintro; exact hok
    iintro ⟨Hw,Hg⟩; iframe Hg; iintro H; iframe H Hw
  have hr : E.lpRow = none := Classical.byContradiction (fun hn => h (.inl hn))
  have ht : E.rawTag = none := Classical.byContradiction (fun hn => h (.inr hn))
  iexists none,Post
  simp only [lease.domainPre, lease.domainPost, Option.getD_none, apply.domainGateAt,ht,apply.domainGate]
  iframe Hc
  isplitl [Hg]
  · iapply Hg; ipureintro; exact Or.inl hr
  iintro Hd
  isplitl [Hd]
  · iintro -; iexact Hd
  iintro H; iframe H; iapply Hw; ipureintro; exact hok

/-- An incoming snapshot replaces the entire domain, including when
the incoming table happens to be the same as the previous one. -/
theorem srvTag_replace (E : apply.AEnv GF) (r : ReadNames) (A B : List EntryModel)
    (L T : List w64) (hp : A <+: B)
    (he : (E.lpRow ≠ none ∨ E.lm = .revocable) → ∀ id,
      id ∈ (kvLeases r.kv (r.raft.pre ++ B)).ids ↔ id ∈ T) :
    srvTag E r A ∗ srvRLogLb r.raft B ∗ apply.domainGateAt E L ∗
      lease.leaseHandles (mvcc.api.mvccLeases E.γ) L ⊢
    ∃ D, lease.domainIn D (mvcc.api.mvccLeases E.γ) L T True ∗
      (lease.domainOut D (mvcc.api.mvccLeases E.γ) T -∗
        lease.leaseHandles (mvcc.api.mvccLeases E.γ) T ∗ apply.domainGateAt E T ∗ srvTag E r B) := by
  iintro ⟨Ht,#HB,Hg,Hh⟩
  ihave ⟨%hmode,Ht⟩ : ⌜E.rawTag ≠ none → E.lm = .revocable⌝ ∗ srvTag E r A $$ [Ht]
  · by_cases h : E.rawTag = none
    · iframe Ht; ipureintro; intro hn; contradiction
    have hn : E.lpRow ≠ none ∨ E.rawTag ≠ none := .inr h
    simp only [srvTag,ite_eq_left hn]
    cases ht : E.rawTag with
    | none => contradiction
    | some p =>
      obtain ⟨δ,W⟩ := p
      simp only [rawPermit,ht]
      icases Ht with ⟨Hw,#Hrd,⟨%hw,Hp⟩⟩
      iframe Hw Hrd Hp
      isplitr; · ipureintro; exact fun _ => hw.2
      ipureintro; exact hw
  ihave Ht := srvTag_mono E r _ _ hp $$ Ht
  ihave Hplan := srvTag_plan E r B L True T (fun X => X) iprop(True) (fun h _ => he (h.imp_right hmode)) $$ [Ht]
  · iframe HB
    isplitl
    · iintro -; iexact Ht
    iintro -; itrivial
  iunfold apply.domainPlan at Hplan
  icases Hplan $$ Hg with ⟨%D,%X,Hd,Hx,Hback⟩
  iexists D; iunfold lease.domainIn; iunfold lease.domainOut
  iframe Hh Hd
  iintro ⟨Hh,Hd⟩
  icases Hback $$ Hd with ⟨Hg,Hback⟩
  isimp only [ite_eq_left trivial] at Hg
  ihave Hx := Hx $$ %trivial
  icases Hback $$ Hx with ⟨-,Ht⟩
  iframe Hh Hg Ht

end Perennial.EtcdGrove
