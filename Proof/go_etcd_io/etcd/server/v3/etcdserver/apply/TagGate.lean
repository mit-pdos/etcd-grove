/- On the ordinary apply path the lease table is threaded through each
applier layer. Lend the journal writer to exactly the operation that can
change that table. On a rejected operation the caller keeps the writer. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftpb
public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseDomain

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.leaseTags
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics] [go_etcd_io.etcd.server.v3.lease.Assumptions]

def gate (δ : GName) (W : List EntryModel → IProp GF) (L : List w64) : IProp GF :=
  iprop(∃ T : List w64, ∃ A : List EntryModel, dghostVar δ (.own (1 : Qp).half) (T,A) ∗
    (⌜L ≠ T⌝ -∗ dghostVar δ (.own (1 : Qp).half.half) (T,A) ∗ W A))

def permit (δ : GName) : IProp GF :=
  iprop(∃ T : List w64, ∃ A : List EntryModel, dghostVar δ (.own (1 : Qp).half) (T,A))

def step (δ γl : GName) (W : List EntryModel → IProp GF) (T L : List w64) : IProp GF :=
  iprop(gate δ W T -∗ lease.domainStep γl L ⊤ (gate δ W L))

theorem new_gate (L : List w64) :
    ⊢ |==> ∃ δ, permit (GF := GF) δ ∗ ∀ W : List EntryModel → IProp GF, gate δ W L := by
  unfold permit gate
  imod dghostVar_alloc (GF := GF) (L, ([] : List EntryModel)) with ⟨%δ,H⟩
  icases dghostVar_split δ (L, ([] : List EntryModel)) (.own (1 : Qp).half) (.own (1 : Qp).half)
      $$ [H] with ⟨H,H'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact H
  imodintro; iexists δ
  isplitl [H]
  · iexists L, []; iexact H
  iintro %W; iexists L, []; iframe H'
  iintro %h; exact absurd rfl h

theorem reset (δ : GName) (W : List EntryModel → IProp GF) (T L : List w64) :
    permit δ ∗ gate δ W T ==∗ permit δ ∗ gate δ W L := by
  unfold permit gate
  iintro ⟨⟨%U,%P,H⟩,%V,%Q,H',-⟩
  imod dghostVar_update_halves (L, ([] : List EntryModel)) δ _ _ $$ H H' with ⟨H,H'⟩
  imodintro
  isplitl [H]
  · iexists L, []; iexact H
  iexists L, []; iframe H'; iintro %h; exact absurd rfl h

theorem arm (δ γl : GName) (W : List EntryModel → IProp GF) (T L : List w64)
    (A : List EntryModel) (ok : Prop) :
    permit (GF := GF) δ ∗ gate δ W T ∗ W A ∗
      (⌜ok⌝ -∗ W A -∗ lease.domainStep γl L ⊤ (W A)) ⊢
      |={⊤}=> gate δ W T ∗ (⌜ok⌝ -∗ step δ γl W T L) ∗
        (∀ L' : List w64, ⌜L' ≠ T ↔ ok⌝ -∗ gate δ W L' ={⊤}=∗ gate δ W L' ∗ permit δ ∗ W A) := by
  unfold permit gate step
  iintro ⟨⟨%T₀,%A₀,H1⟩,⟨%T₁,%A₁,H2,-⟩,HW,Hstep⟩
  imod dghostVar_update_halves (T,A) δ _ _ $$ H1 H2 with ⟨H1,H2⟩
  imodintro
  isplitl [H1]
  · iexists T,A; iframe H1; iintro %h; exact absurd rfl h
  by_cases hok : ok
  rotate_left
  · isplitr
    · iintro %h; contradiction
    iintro %L' - Hg
    imodintro; iframe Hg HW
    iexists T,A; iexact H2
  icases dghostVar_split δ (T,A) (.own (1 : Qp).half.half) (.own (1 : Qp).half.half)
      $$ [H2] with ⟨Ht,Ht'⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact H2
  isplitl [Ht HW Hstep]
  · iintro - Hg
    iunfold gate at Hg
    icases Hg with ⟨%U,%B,Hg,-⟩
    ihave %he := dghostVar_agree _ _ _ _ _ $$ Ht Hg
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    ihave Hcb := Hstep $$ %hok HW
    iunfold lease.domainStep at Hcb
    iunfold lease.domainStep
    iintro %lr %hs %σ %h #Hp #Hhs Hd
    imod Hcb $$ %lr %hs %σ %h Hp Hhs Hd with ⟨Hd,HW⟩
    imodintro; iframe Hd
    iunfold gate
    iexists T,A; iframe Hg; iintro -; iframe Ht HW
  iintro %L' %hl ⟨%U,%B,Hg,Hw⟩
  ihave %he := dghostVar_agree _ _ _ _ _ $$ Ht' Hg
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  ihave ⟨Ht,HW⟩ := Hw $$ %(hl.mpr hok)
  ihave Ht2 : dghostVar δ (.own (1 : Qp).half) (T,A) $$ [Ht Ht']
  · icombine Ht Ht' as Ht
    iexact Ht
  imod dghostVar_update_halves (L',A) δ _ _ $$ Ht2 Hg with ⟨H1,H2⟩
  imodintro
  isplitl [H1]
  · iexists L',A; iframe H1; iintro %h; exact absurd rfl h
  isplitl [H2]
  · iexists L',A; iexact H2
  iexact HW

end Perennial.EtcdGrove.leaseTags
