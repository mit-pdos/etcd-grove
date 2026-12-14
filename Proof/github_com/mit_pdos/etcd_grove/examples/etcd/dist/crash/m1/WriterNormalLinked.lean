/- I-L. The normal-entry handler at the installed writer and `srvPr`, at the Stage 1 names (`stageNames`), on every arm
(zeldovich-4's applyNormal lead, 2026-12-13/14): the replay, an entry with no data, and with `v3` the requests that
leave the rest image alone, through codex-1's `hookClose_writer_unchanged` (#92 7684963952), and a cluster save,
through `writerCluster_close` (D67 lead 24's `cc`, #92 7684984760; its `PrB` by codex-1's `srvBeHooked_prB`); a
grant, a revocation and any other admin step are not admitted at these names (codex-1's ruling, #92 7685089364). -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterBatchPhysical
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCluster
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClosesQ
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvLinkCloseQ

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open etcd_dist.Skel

private theorem batchMeta_nodata (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    crevOf γk (A ++ [m]) = crevOf γk A ∧ kvClaim γk (A ++ [m]) = kvClaim γk A := by
  constructor
  · rw [crevOf_snoc]; unfold kvCrevEntry; rw [ite_eq_left ht, ite_eq_left hd]
  · rw [kvClaim_snoc]; unfold claimStep; rw [ite_eq_right (fun h => h.2.1 hd)]

private theorem batchMeta_cluster (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet) :
    crevOf γk (A ++ [m]) = crevOf γk A ∧ kvClaim γk (A ++ [m]) = kvClaim γk A := by
  constructor
  · rw [crevOf_snoc]; unfold kvCrevEntry
    rw [ite_eq_left ht, ite_eq_right hd, hdec]
    exact apply.dispatchCrev_nonCmp _ _ _ _ (by rcases hk with h | h <;> rw [h] <;> decide)
  · rw [kvClaim_snoc]; unfold claimStep
    split
    · rcases hk with h | h <;> simp [hdec, h]
    · rfl

/-- I-L. An empty normal entry's skip at the installed writer: both models unchanged (`kvModel_snoc_nonwrite`,
`ilModel_nodata`), `skip_done_writer`. -/
theorem skip_nodata_writer (γil : GName) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName)
    (E : apply.AEnv GF) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (hp : s.pending = false)
    (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢
      srvLatePub γw γr E -∗ srvRLogLb γr.raft (A ++ [m]) -∗ applyThread γ s ={⊤}=∗ applyThread γ { s with p := i } :=
  skip_done_writer γ s i γr γw E k0 γil A m hp hi hlt hlen (kvModel_snoc_nonwrite γr.kv A m (Or.inl hd)) (batchMeta_nodata γr.kv A m ht hd)
    (ilModel_nodata γr k0 A m ht hd)

/-- I-L. The writer link reads the published prefix's lower bound as the server link does (`writerLink_opened`,
`srvLink_lb`): `srvNxT_entry_at`'s `hread` (as in `writerCluster_pre`). -/
theorem writerLink_lbRead (γil : GName) (γ : ApplyNames) (γr : ReadNames) (γw : GName) (k0 : Nat) (st : ApplyState)
    (nm : SrvLate) :
    latePub γw nm ∗ lendHalf γw false ∗ consLk γ (writerLink (srvLink (GF := GF) γr.raft.raft γw) γr k0 γil) st ⊢
      lendHalf γw false ∗ consLk γ (writerLink (srvLink γr.raft.raft γw) γr k0 γil) st ∗
        monoNatLbOwn nm.γp (uint.nat st.p) := by
  iintro ⟨#Hp, Hlh, HL⟩
  icases writerLink_opened γ γr γw k0 γil st nm $$ [$Hp $HL] with ⟨HL, Hil⟩
  icases srvLink_lb γ γr.raft.raft γw st nm $$ [$Hp $Hlh $HL] with ⟨Hlh, HL, #Hlb⟩
  iframe Hlh Hlb
  iapply writerLink_close_opened γ γr γw k0 γil st nm $$ [$Hp $HL $Hil]

/-- I-L. An entry that leaves the rest image alone by dispatch (`keepsRestE`) leaves the writer's image alone
(`noRestChange`). -/
theorem ilModel_keepsRestE (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (hk : keepsRestE m) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  obtain ⟨ht, hd, rq, hdec, h1, h2, h3, h4, h5⟩ := hk
  exact noRestChange γr k0 A m rq ht hd hdec ⟨h1, h2, h3, h4, h5⟩

/-- I-L. **The installed writer's normal-entry steps** (`NormalLinkOps`): the target read through `writerLink_lbRead`,
the skip `skip_done_writer` and the close `hookClose_writer_unchanged` (codex-1), at the image identity
`ilModel_keepsRestE`. -/
theorem writerNormalOps (γil : GName) :
    NormalLinkOps (GF := GF) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) where
  nxT γ st γr γw E k0 A m hlen hi hlt :=
    srvNxT_entry_at γ st γr γw E A m hlen hi hlt _ (writerLink_lbRead γil γ γr γw k0 st)
  skip γ s i γr γw E k0 A m hp hi hlt hlen hk hid hmeta :=
    skip_done_writer γ s i γr γw E k0 γil A m hp hi hlt hlen hid hmeta (ilModel_keepsRestE γr k0 A m hk)
  close := fun γ TM γr γw E k0 A m st ci b rt hlen hpre {_ _ _ _ _ _} hk hid =>
    hookClose_writer_unchanged k0 γil γ TM γr γw E A m st ci b rt hlen hpre (ilModel_keepsRestE γr k0 A m hk) hid

/-- I-L. A cluster save that changed no bucket of the rest image (`hbk`) leaves the writer's image alone: the leases and
the auth state are a cluster save's to keep (`cluster_nonwrite`), the buckets `hbk`'s. -/
theorem ilModel_cluster_noEff (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .clusterVersionSet ∨ apply.dispatchKind rq = .clusterMemberAttrSet)
    (hv : uint.Z γr.kv.c0 < uint.Z m.index)
    (hbk : (apply.restAfter rq true (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))).bk =
      (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk) :
    ilModel γr k0 (A ++ [m]) = ilModel γr k0 A := by
  have hnon : ∀ q, apply.irrDecode m.data = some q → ¬ writeKind (apply.dispatchKind q) := by
    intro q heq
    have he := Option.some.inj (heq.symm.trans hdec)
    subst q
    exact cluster_nonwrite rq hk
  have hau (c : w64) (ch : apply.Chain) (s : OnState) : (kvEntryOn c ch s m).1 = s.1 := by
    apply kvEntryOn_fst_of_not_adm
    rintro ⟨-, -, q, hq, -, h, -⟩
    have eq := Option.some.inj (hq.symm.trans hdec)
    subst q
    rcases hk with hkind | hkind <;> simp [hkind, adminDispatchKind] at h
  have hlease : kvLeases γr.kv ((γr.raft.pre ++ A) ++ [m]) = kvLeases γr.kv (γr.raft.pre ++ A) :=
    kvLeases_snoc_nonwrite _ _ m (.inr (.inr hnon))
  unfold ilModel
  rw [← List.append_assoc, hlease, restModelAt_append, restEntry_normal _ m rq _ ht hd hdec, decide_eq_true hv, hbk]
  simp only [srvImgModelOn, kvRaftOfOn_snoc, hau]

/-- I-L. (D67 lead 24) **The installed writer's cluster save** (`NormalClusterOps`): the close `writerCluster_close`,
and the skip of a save that changed nothing, `skip_done_writer` at `ilModel_cluster_noEff`. -/
theorem writerClusterOps (γil : GName) :
    NormalClusterOps (GF := GF) (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil)
      (fun γr k0 ls => srvPr γr k0 ls) where
  close γ TM γr γw E k0 A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids _ :=
    writerCluster_close γ TM γr γw E k0 γil A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids
  skip γ s i γr γw E k0 A m rq hp hi hlt hlen ht hd hdec hk hv hbk hid _ := by
    iintro #Hinv #Hp - #Hlb Hst
    iapply skip_done_writer γ s i γr γw E k0 γil A m hp hi hlt hlen hid (batchMeta_cluster γr.kv A m rq ht hd hdec hk)
      (ilModel_cluster_noEff γr k0 A m rq ht hd hdec hk hv hbk) $$ Hinv Hp Hlb Hst

/-- I-L. **The installed writer's normal-entry steps pinned at `γr.raft.raft.boot.length`**. -/
theorem writerNormalOpsBoot (γil : GName) :
    NormalLinkOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil) where
  nxT γ st γr γw E _ A m hlen hi hlt :=
    srvNxT_entry_at γ st γr γw E A m hlen hi hlt _ (writerLink_lbRead γil γ γr γw γr.raft.raft.boot.length st)
  skip γ s i γr γw E _ A m hp hi hlt hlen hk hid hmeta :=
    skip_done_writer γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid hmeta
      (ilModel_keepsRestE γr γr.raft.raft.boot.length A m hk)
  close := fun γ TM γr γw E _ A m st ci b rt hlen hpre {_ _ _ _ _ _} hk hid =>
    hookClose_writer_unchanged γr.raft.raft.boot.length γil γ TM γr γw E A m st ci b rt hlen hpre
      (ilModel_keepsRestE γr γr.raft.raft.boot.length A m hk) hid

/-- I-L. Before any normal entry (`m.typ = 0`), the committed prefix `A` is past the boot log (`srvBootPast_normal_inv`
at `k0 := 0`), so `restModelAt_catch_inv` equates the full `RestM` state at `k0` and at `boot.length`. -/
private theorem restModelAt_eq_boot_of_normal (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
      ⌜restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A) =
        restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A)⌝ := by
  iintro ⟨#Hlog, #Hlb⟩
  ihave #HlbA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ Hlb
  ihave %Hbp := srvBootPast_normal_inv γr.raft 0 A m ht $$ [$Hlog $Hlb]
  ihave #Hlog2 := Hlog
  iunfold srvRaftLogInv at Hlog2
  icases Hlog2 with ⟨-, -, -, -, %Hpre, -⟩
  have hbl : γr.raft.raft.boot.length ≤ A.length := by
    unfold srvBootPast at Hbp; rw [Hpre, List.nil_append] at Hbp; omega
  ihave %hcatch := restModelAt_catch_inv γr k0 A hc0 hbl $$ [$Hlog $HlbA]
  ipureintro
  rw [hcatch, restModelAt_full _ _ _ _ (Nat.le_refl _)]

/-- I-L. **The installed writer's cluster save pinned at `γr.raft.raft.boot.length`**, transporting arbitrary `k0` via
`srvBootPast_normal_inv` (at `k0 := 0`) and `restModelAt_catch_inv`. -/
theorem writerClusterOpsBoot (γil : GName) :
    NormalClusterOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPr γr γr.raft.raft.boot.length ls) where
  close γ TM γr γw E k0 A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids hc0 := by
    iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest]
    iapply writerCluster_close γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre rq ht hd hdec hk hv
      d f ids $$ [$Hinv $Hp $Hlog $Hlb]
  skip γ s i γr γw E k0 A m rq hp hi hlt hlen ht hd hdec hk hv hbk hid hc0 := by
    iintro #Hinv #Hp #Hlog #Hlb Hst
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest] at hbk
    iapply skip_done_writer γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid (batchMeta_cluster γr.kv A m rq ht hd hdec hk)
      (ilModel_cluster_noEff γr γr.raft.raft.boot.length A m rq ht hd hdec hk hv hbk) $$ Hinv Hp Hlb Hst

/-- (zeldovich-4, the qo port) **The installed writer's link operations at any share `qo` of `cur`**: the pinned
operations above over the `Opt` closes (`WriterClosesQ`, `WriterBatchCloseQ`, `SrvLinkCloseQ`). -/
theorem writerEntryOpsBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    EntryLinkOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo where
  move γ γr _ lw := lkMoveK_writer γ γr.raft.raft lw γr γr.raft.raft.boot.length γil
  advance γ γr _ lw := lkStep_writer_advance γ γr lw γr.raft.raft.boot.length γil
  skip γ s i γr γw E k0 A m hp hi hlt hlen hid cm ht hd hc hc0 := by
    iintro #Hinv #Hp #Hlog #Hlb Hst
    ihave #HlbA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ Hlb
    ihave %hbk1 := restModelAt_bk_inv γr k0 A hc0 $$ [$Hlog $HlbA]
    have hbk : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A)).bk := by
      rw [hbk1, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    rw [hbk] at hc
    iapply skip_done_writerOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid (batchMeta_nonNormal γr.kv A m ht)
      (ilModel_rejected γr γr.raft.raft.boot.length A m cm ht hd hc) $$ Hinv Hp Hlb Hst
  close γ TM γr γw E k0 A m st ci b rt hlen hpre hid cm ht hd s γa hm d hb f bk bk' hbk hbk' hc0 := by
    iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
    ihave #HlbA := srvRLogLb_mono γr.raft A (A ++ [m]) (List.prefix_append A [m]) $$ Hlb
    ihave %hbk1 := restModelAt_bk_inv γr k0 A hc0 $$ [$Hlog $HlbA]
    ihave %hbk2 := restModelAt_bk_inv γr k0 (A ++ [m]) hc0 $$ [$Hlog $Hlb]
    have hA : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A)).bk := by
      rw [hbk1, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    have hAm : (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).bk =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ (A ++ [m]))).bk := by
      rw [hbk2, restModelAt_full _ _ _ _ (Nat.le_refl _)]
    have hbkB : bk = (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ A))).bk :=
      hbk.trans (restLeasesWith_bk_congrIL f _ _ _ hA)
    have hbk'B : ∀ n, membership.clusterBkts n → bk'.lookup n =
        (restModelAt γr.kv.c0 γr.raft.raft.boot γr.raft.raft.boot.length (γr.raft.pre ++ (A ++ [m]))).bk.lookup n :=
      fun n hn => (hbk' n hn).trans (by rw [hAm])
    iapply writerEntry_closeOpt qo γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre hid cm ht hd
      s γa hm d hb f bk bk' hbkB hbk'B W $$ [$Hinv $Hp $Hlog $Hlb]

theorem writerNormalOpsBootOpt (γil : GName) (qo : Option Qp) :
    NormalLinkOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil) qo where
  nxT γ st γr γw E _ A m hlen hi hlt :=
    srvNxT_entry_atOpt qo γ st γr γw E A m hlen hi hlt _ (writerLink_lbRead γil γ γr γw γr.raft.raft.boot.length st)
  skip γ s i γr γw E _ A m hp hi hlt hlen hk hid hmeta :=
    skip_done_writerOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid hmeta
      (ilModel_keepsRestE γr γr.raft.raft.boot.length A m hk)
  close := fun γ TM γr γw E _ A m st ci b rt hlen hpre {_ _ _ _ _ _} hk hid =>
    hookClose_writer_unchangedOpt γr.raft.raft.boot.length γil qo γ TM γr γw E A m st ci b rt hlen hpre
      (ilModel_keepsRestE γr γr.raft.raft.boot.length A m hk) hid

theorem writerClusterOpsBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    NormalClusterOps (GF := GF) (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo where
  close γ TM γr γw E k0 A m st ci b rt hlen hpre rq ht hd hdec hk hv d f ids hc0 := by
    iintro ⟨#Hinv, #Hp, #Hlog, #Hlb⟩
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest]
    iapply writerCluster_closeOpt qo γ TM γr γw E γr.raft.raft.boot.length γil A m st ci b rt hlen hpre rq ht hd hdec hk hv
      d f ids W $$ [$Hinv $Hp $Hlog $Hlb]
  skip γ s i γr γw E k0 A m rq hp hi hlt hlen ht hd hdec hk hv hbk hid hc0 := by
    iintro #Hinv #Hp #Hlog #Hlb Hst
    ihave %hrest := restModelAt_eq_boot_of_normal γr k0 A m ht hc0 $$ [$Hlog $Hlb]
    rw [hrest] at hbk
    iapply skip_done_writerOpt qo γ s i γr γw E γr.raft.raft.boot.length γil A m hp hi hlt hlen hid (batchMeta_cluster γr.kv A m rq ht hd hdec hk)
      (ilModel_cluster_noEff γr γr.raft.raft.boot.length A m rq ht hd hdec hk hv hbk) $$ Hinv Hp Hlb Hst

theorem skip_nodata_writerOpt (γil : GName) (qo : Option Qp) (γ : ApplyNames) (s : ApplyState) (i : w64) (γr : ReadNames) (γw : GName)
    (E : apply.AEnv GF) (k0 : Nat) (A : List EntryModel) (m : EntryModel) (hp : s.pending = false)
    (hi : i = s.p + 1) (hlt : uint.Z s.p < uint.Z i) (hlen : uint.Z γr.raft.ai0 + A.length + 1 = uint.Z i)
    (ht : m.typ = W32 0) (hd : m.data = []) :
    inv applyN (consInv (GF := GF) γ TRow.triv (writerLink (srvLink γr.raft.raft γw) γr k0 γil)) ⊢
      srvLatePub γw γr E -∗ srvRLogLb γr.raft (A ++ [m]) -∗ applyThreadOpt γ qo s ={⊤}=∗ applyThreadOpt γ qo { s with p := i } :=
  skip_done_writerOpt qo γ s i γr γw E k0 γil A m hp hi hlt hlen (kvModel_snoc_nonwrite γr.kv A m (Or.inl hd)) (batchMeta_nodata γr.kv A m ht hd)
    (ilModel_nodata γr k0 A m ht hd)

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- I-L. **`applyEntryNormal.specOnStage` at the installed writer and `srvPr`** (`specOn` at the Stage 1 names:
`wp_proofOnG` at `writerEntryOps`, `writerNormalOps`, `writerClusterOps` and `skip_nodata_writer`). -/
theorem EtcdServer.wp_applyEntryNormalWriterPart (γil : GName) :
    EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr k0 lw => writerLink (srvLink γr.raft.raft lw) γr k0 γil) (fun γr k0 ls => srvPr γr k0 ls) :=
  EtcdServer.applyEntryNormal.wp_proofOnG raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex notify.Notifier.wp_Notify
    EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply apply.uberApplier.wp_Apply errors.wp_Is
    v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds _ _
    (writerEntryOps γil) (writerNormalOps γil) (writerClusterOps γil)
    (fun γ s i γr γw E k0 A m hp hi hlt hlen ht hd => skip_nodata_writer γil γ s i γr γw E k0 A m hp hi hlt hlen ht hd)

/-- I-L. **`applyEntryNormal.specOnStage` at the installed writer and `srvPr` pinned at `γr.raft.raft.boot.length`**
(matches `stageLink γil` and `stagePr` on `stageNames γr`, transporting arbitrary `k0`). -/
theorem EtcdServer.wp_applyEntryNormalWriterBoot (γil : GName) :
    EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => srvPr γr γr.raft.raft.boot.length ls) :=
  EtcdServer.applyEntryNormal.wp_proofOnG raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex notify.Notifier.wp_Notify
    EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply apply.uberApplier.wp_Apply errors.wp_Is
    v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds _ _
    (writerEntryOpsBoot γil) (writerNormalOpsBoot γil) (writerClusterOpsBoot γil)
    (fun γ s i γr γw E _ A m hp hi hlt hlen ht hd =>
      skip_nodata_writer γil γ s i γr γw E γr.raft.raft.boot.length A m hp hi hlt hlen ht hd)


/-- I-L (zeldovich-4, the qo port). **`wp_applyEntryNormalWriterBoot` at any share `qo` of `cur`**: `wp_proofOnG` at the
pinned writer operations over the `Opt` closes. -/
theorem EtcdServer.wp_applyEntryNormalWriterBootOpt (γil : GName) (qo : Option Qp) (W : WriterPr GF := .ordinary) :
    EtcdServer.applyEntryNormal.specOnStage (GF := GF) (hG := hG)
      (fun γr _ lw => writerLink (srvLink γr.raft.raft lw) γr γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo :=
  EtcdServer.applyEntryNormal.wp_proofOnG raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm
    consistentIndex.wp_ConsistentIndex consistentIndex.wp_SetConsistentIndex notify.Notifier.wp_Notify
    EtcdServer.wp_isLeader config.ServerConfig.wp_ElectionTimeout apply.wp_Apply apply.uberApplier.wp_Apply errors.wp_Is
    v3alarm.AlarmStore.wp_Get EtcdServer.wp_Logger zap.wp_String zap.wp_Int64 zap.wp_Error go_humanize.wp_Bytes
    zap.Logger.wp_Warn EtcdServer.wp_GoAttach EtcdServer.wp_MemberID mvcc.api.mvccApi_persistent_law_holds
    mvcc.api.mvccApi_mvccState_reachable_law_holds _ _
    (writerEntryOpsBootOpt γil qo W) (writerNormalOpsBootOpt γil qo) (writerClusterOpsBootOpt γil qo W)
    (fun γ s i γr γw E _ A m hp hi hlt hlen ht hd =>
      skip_nodata_writerOpt γil qo γ s i γr γw E γr.raft.raft.boot.length A m hp hi hlt hlen ht hd)

end linked
end EtcdGrove
end Perennial
