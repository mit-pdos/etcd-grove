/- I-L. Defs tier. **The no-write steps at the combined link `crLink`** (codex-1 #92 7708405437): the skip of an entry
that writes nothing (`skip_done_crQ`/`skip_done_crOpt`, `skip_nodata_crOpt`, `skip_crOpt` in `NormalLinkOps.skip`'s
form) and the target read (`nxT_crOpt`, `NormalLinkOps.nxT`'s form), with the same inputs as the installed writer's
(`WriterBatchCloseQ.skip_done_writerQ`, `WriterNormalLinked`). Only `p` moves: the last-write half stays at the
unchanged `eff`, the revision share is reindexed from the committed prefix `A` to `A ++ [m]` (`hmeta`'s first half),
and the lent arm stays lent (`lentAt_mono`). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchCloseQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalF

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 640000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- An empty normal entry leaves the revision and the claim (`WriterNormalLinked`'s private `batchMeta_nodata`). -/
private theorem batchMeta_nodata_cr (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    crevOf γk (A ++ [m]) = crevOf γk A ∧ kvClaim γk (A ++ [m]) = kvClaim γk A := by
  constructor
  · rw [crevOf_snoc]; unfold kvCrevEntry; rw [ite_eq_left ht, ite_eq_left hd]
  · rw [kvClaim_snoc]; unfold claimStep; rw [ite_eq_right (fun h => h.2.1 hd)]

/-- `WriterNormalLinked.ilModel_keepsRestE` (a linking module), restated here. -/
private theorem ilModel_keepsRestE_cr (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (hk : keepsRestE m) : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  obtain ⟨ht, hd, rq, hdec, h1, h2, h3, h4, h5⟩ := hk
  exact noRestChangeE γr k0 A m rq ht hd hdec ⟨h1, h2, h3, h4, h5⟩

/-- The writer agreement's step at a skip (`skip_done_writerQ`'s, alone). -/
theorem restLinkAt_skip (γr : ReadNames) (k0 : Nat) (ls : GName) (s : ApplyState) (i : w64)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi' : uint.Z i = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    srvRLogLb (GF := GF) γr.raft (A ++ [m]) ∗ restLinkAt γr k0 ls s ⊢ |==> restLinkAt γr k0 ls { s with p := i } := by
  iintro ⟨#HB, Hil⟩
  ihave #Hid : ilIdRow γr k0 (uint.Z i) $$ []
  · iunfold ilIdRow
    iintro !> %A' #HA %ha
    have hl : A'.length = (A ++ [m]).length := by simp; omega
    ihave %he := srvRLogLb_eq_of_len γr A' (A ++ [m]) hl $$ [$HA $HB]
    ipureintro; rw [he, List.dropLast_concat]; exact hiI
  ihave #Hreach : ilReach γr (uint.Z i) $$ []
  · iunfold ilReach
    iexists (A ++ [m])
    iframe HB
    ipureintro; simp; omega
  iunfold restLinkAt at Hil
  icases Hil with ⟨%e, %he, #Hmeta, Hil⟩
  ihave #Hnext := batchMetaRows_skip γr s.eff s.p i A m hi' hlen hmeta $$ [$Hmeta $HB]
  imod il_skip γr k0 ls {s with eff := e} {s with eff := e, p := i} i hp hi' rfl rfl hp
    $$ [$Hid $Hreach $Hil] with Hil
  imodintro
  iunfold restLinkAt
  iexists e
  iframe Hil Hnext
  ipureintro; exact he

/-- **The skip step of the combined link**: the server link by `lkStep_srvLink_skipId`, the writer agreement by
`restLinkAt_skip`, the last-write half at the same `eff`, the revision share moved from the prefix `A` (ending at
`p`) to `A ++ [m]` (ending at `i`) at the same value (`hmeta.1`); the lent arm stays lent. -/
theorem lkStep_cr_skip (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName) (A : List EntryModel) (m : EntryModel) (hp : s.pending = false)
    (hi' : uint.Z i = uint.Z s.p + 1)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    lkStep γ (crLink (GF := GF) γr γw k0 γil)
      iprop(srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])) s { s with p := i } := by
  have hS := lkStep_srvLink_skipId γ γr.raft.raft γw
    iprop(srvLatePub γw γr E ∗ srvRLogLb γr.raft (A ++ [m])) s i hp hi'
    (fun nm => idRow_of_pub γw γr E A m i hlen hid nm)
    (by
      iintro ⟨⟨Hp, -⟩, HB⟩
      iunfold srvLatePub at Hp
      icases Hp with ⟨%nm, Hp, -⟩
      iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB])
    (lpAdv_id γw γ.ph γr E A m (uint.Z i) hlen.symm hmeta.2)
  unfold lkStep at hS
  have hpA : uint.Z s.p = uint.Z γr.raft.ai0 + A.length := by omega
  unfold lkStep
  iintro ⟨⟨#HP, #HB⟩, HL⟩
  ihave #Hq := HP
  iunfold srvLatePub at Hq
  icases Hq with ⟨%nm, #Hn, -⟩
  ihave #HA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ HB
  iunfold consLk at HL
  simp only [crLink, writerLink, writeLink, revisionLink]
  icases HL with (⟨HB0, -⟩ | ⟨#He, ⟨(⟨HL, Hr⟩ | ⟨%n, #Hpub2, Hlent⟩), Hw⟩, Hil⟩)
  · iexfalso
    icases HB0 with ⟨HB0, -⟩
    iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hn $HB0]
  · ihave HL : consLk γ (srvLink γr.raft.raft γw) s $$ [HL]
    · iunfold consLk; iright; iframe He HL
    imod hS $$ [HL] with HL
    · iframe HP HB HL
    iunfold consLk at HL
    icases HL with (⟨HB1, -⟩ | ⟨-, HL⟩)
    · iexfalso; iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hn $HB1]
    imod restLinkAt_skip γr k0 γ.ph.ls s i A m hp hi' hlen hmeta hiI $$ [$HB $Hil] with Hil
    imodintro
    iunfold consLk
    iright
    simp only
    iframe He Hw Hil
    ileft
    iframe HL
    icases Hr with (⟨%nm', %D, #Hn', #HD, %hd, Hcr⟩ | Hd)
    · ihave %hD := srvRLogLb_eq_of_len γr D A (by omega) $$ [$HD $HA]
      subst D
      ileft
      iexists nm', (A ++ [m])
      iframe Hn' HB
      rw [hmeta.1]
      iframe Hcr
      ipureintro; simp only [List.length_append, List.length_singleton]; omega
    iright
    iexact Hd
  · imod restLinkAt_skip γr k0 γ.ph.ls s i A m hp hi' hlen hmeta hiI $$ [$HB $Hil] with Hil
    imodintro
    iunfold consLk
    iright
    simp only
    iframe He Hw Hil
    iright
    iexists n
    iframe Hpub2
    iapply lentAt_mono n s { s with p := i } (fun h => h) $$ Hlent

/-- `skip_done_writerQ` at the combined link `crLink`: the same inputs (the two batch metadata equalities `hmeta`
included), no batch-lock premise. -/
theorem skip_done_crQ (q : Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName) (E : apply.AEnv GF)
    (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadQ γ q s ={⊤}=∗ applyThreadQ γ q { s with p := i } := by
  have hi' : uint.Z i = uint.Z s.p + 1 := by subst hi; word
  have hstep := lkStep_cr_skip γ s i γr γw E k0 γil A m hp hi' hlen hid hmeta hiI
  iintro #Hinv #Hp #Hlb Hst
  ihave Hw : iprop(□ (True : IProp GF) -∗ □ (True : IProp GF)) $$ []
  · iintro #H; iexact H
  iapply (skip_doneRQ (Rw := TRow.triv) γ q s i hp hi hlt _ _ hstep) $$ Hinv Hw [Hp Hlb] Hst
  iframe Hp Hlb

/-- `skip_done_writerOpt` at the combined link (`skip_done_crQ` at `qo.getD (1/2)`). -/
theorem skip_done_crOpt (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName)
    (E : apply.AEnv GF) (k0 : Nat) (γil : GName)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A)
    (hiI : ilModel γr k0 (A ++ [m]) = ilModel γr k0 A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i } := by
  simp only [applyThreadOpt_eq_Q]
  exact skip_done_crQ (qo.getD (1 : Qp).half) γ s i γr γw E k0 γil A m hp hi hlt hlen hid hmeta hiI

/-- `skip_nodata_writerOpt` at the combined link: an empty normal entry's skip. -/
theorem skip_nodata_crOpt (γil : GName) (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (hp : s.pending = false)
    (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢
      srvLatePub γw γr E -∗ srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i } :=
  skip_done_crOpt qo γ s i γr γw E k0 γil A m hp hi hlt hlen (kvModel_snoc_nonwrite γr.kv A m (Or.inl hd))
    (batchMeta_nodata_cr γr.kv A m ht hd) (ilModel_nodata γr k0 A m ht hd)

/-- `NormalLinkOps.skip` at `fun γr k0 lw => crLink γr lw k0 γil` (`skip_done_crOpt` at `ilModel_keepsRestE`). -/
theorem skip_crOpt (γil : GName) (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames)
    (γw : GName) (E : apply.AEnv GF) (k0 : Nat)
    (A : List EntryModel) (m : EntryModel) (hp : s.pending = false) (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i)
    (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i) (hk : keepsRestE m)
    (hid : kvModel γr.kv (A ++ [m]) = kvModel γr.kv A)
    (hmeta : crevOf γr.kv (A ++ [m]) = crevOf γr.kv A ∧ kvClaim γr.kv (A ++ [m]) = kvClaim γr.kv A) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i } :=
  skip_done_crOpt qo γ s i γr γw E k0 γil A m hp hi hlt hlen hid hmeta (ilModel_keepsRestE_cr γr k0 A m hk)

/-- `writerLink_lbRead` at the combined link: the server link's counter lower bound (`srvLink_lb`); the lent arm is
refuted by the apply thread's lend half at `false`. -/
theorem crLink_lbRead (γil : GName) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (k0 : Nat) (st : ApplyState)
    (nm : SrvLate) :
    latePub γw nm ∗ lendRead γw false ∗ consLk γ (crLink (GF := GF) γr γw k0 γil) st ⊢
      lendRead γw false ∗ consLk γ (crLink γr γw k0 γil) st ∗ monoNatLbOwn nm.γp (uint.nat st.p) := by
  iintro ⟨#Hp, Hlh, HL⟩
  iunfold consLk at HL
  simp only [crLink, writerLink, writeLink, revisionLink]
  icases HL with (⟨HB, -⟩ | ⟨#He, ⟨(⟨HL, Hr⟩ | ⟨%n, #Hpub2, Hlent⟩), Hw⟩, Hil⟩)
  · iexfalso
    icases HB with ⟨HB, -⟩
    iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB]
  · ihave HL : consLk γ (srvLink γr.raft.raft γw) st $$ [HL]
    · iunfold consLk; iright; iframe He HL
    icases srvLink_lb γ γr.raft.raft γw st nm $$ [$Hp $Hlh $HL] with ⟨Hlh, HL, #Hlb⟩
    iunfold consLk at HL
    icases HL with (⟨HB1, -⟩ | ⟨-, HL⟩)
    · iexfalso; iapply srvLink_B_pub γr.raft.raft γw nm $$ [$Hp $HB1]
    iframe Hlh Hlb
    iunfold consLk
    iright
    simp only
    iframe He Hw Hil
    ileft
    iframe HL Hr
  · iexfalso
    iunfold lentAt at Hlent
    icases Hlent with ⟨-, Ht⟩
    iunfold lendRead at Hlh
    icases Hlh with ⟨%nm', #Hp', Hh⟩
    iunfold latePub at Hpub2 Hp'
    icombine Hpub2 Hp' gives %Hn
    obtain ⟨-, Hn⟩ := Hn
    have Hn' := Option.some_inj.mp Hn
    subst Hn'
    icombine Hh Ht gives %Hc
    obtain ⟨-, Hc⟩ := Hc
    exact absurd Hc (by decide)

/-- `NormalLinkOps.nxT` at `fun γr k0 lw => crLink γr lw k0 γil`, its signature unchanged
(`srvNxT_entry_atOpt` with `crLink_lbRead`). -/
theorem nxT_crOpt (γil : GName) (qo : Option Qp) (γ : ApplyNames) (st : ApplyState) (γr : ReadNames) (γw : GName)
    (E : apply.AEnv GF) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (hlen : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1) (hi : m.index = st.p + 1)
    (hlt : uint.Z st.p < uint.Z m.index) :
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr γw k0 γil)) ⊢ srvLatePub γw γr E -∗
      srvRLogLb γr.raft (A ++ [m]) -∗ lendRead γw false -∗ applyThreadOpt γ qo st ={⊤}=∗
      lendRead γw false ∗ applyThreadOpt γ qo st ∗ srvNxT γr.raft.raft γw (kvModel γr.kv (A ++ [m])) :=
  srvNxT_entry_atOpt qo γ st γr γw E A m hlen hi hlt _ (crLink_lbRead γil γ γr γw k0 st)

end Perennial.EtcdGrove.etcd_dist.Skel
