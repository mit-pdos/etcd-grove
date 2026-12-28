/- Lean-first (no Rocq counterpart).

**W02 `hVseTorn`, the pure scan** (I-W; #92 7693096177): `ValidSnapshotEntries`' torn result over a WAL that wrote
nothing (`walNzH dH = []`) whose pre-crash history `H0` holds a lone snapshot record at most (`snapLone H0`, what
a history at synced mark 0 holds: `SnapLoneK`, `snapLone_of_histOk`) has only the genesis pair `(0, 0)` as its
newest valid pair: a torn snapshot record is `H0`'s last op, every saved state before it commits below its index
(`scan_commit_le`), so it is never at or below the scan's last commit.

Defs tier: pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalPreRec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardVse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

open Iris go_etcd_io.raft.v3 WalEnc WalFs

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-W) **A lone snapshot record bounds every saved commit of `H0` below its index.** -/
theorem snapLone_savesLe {H0 : List (WalOpG WalEnt)} (hl : snapLone H0) {A B : List (WalOpG WalEnt)}
    {m : SnapshotMetadataM} {al : Bool} (hH : H0 = A ++ WalOpG.snap m al :: B) :
    0 < uint.nat m.Index' ∧ SavesLe (uint.nat m.Index' - 1) (H0.map WalOpG.toM) := by
  have hk : H0[A.length]? = some (WalOpG.snap m al) := by simp [hH]
  obtain ⟨hlen, hpos, hpre⟩ := hl A.length m al hk
  refine ⟨hpos, ?_⟩
  have hB : B = [] := by
    have : H0.length = A.length + 1 + B.length := by simp [hH]; omega
    exact List.eq_nil_of_length_eq_zero (by omega)
  have htake : H0.take A.length = A := by simp [hH]
  rw [htake] at hpre
  intro h es hm he
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
  rw [hH, hB] at hq
  rcases List.mem_append.1 hq with hA | hs
  · obtain ⟨h', rfl, hc⟩ := hpre q hA
    simp only [WalOpG.toM, List.map_nil] at hqe
    injection hqe with e1 _
    subst e1
    omega
  · simp only [List.mem_singleton] at hs
    subst hs
    cases hqe

/-- (I-W) **The torn scan of a WAL that wrote nothing over a lone-snapshot pre-crash history has newest pair
`(0, 0)`.** -/
theorem scan_lone_zero (H0 dH : List (WalOpG WalEnt)) (os : WalHist) (hz : walNzH dH = []) (hl : snapLone H0)
    (hos : ∀ o ∈ os, tornRowPin dH H0 o) :
    walNewestPair (walValidSnaps (dH.map WalOpG.toM ++ os) 0) = some (W64 0, W64 0) := by
  suffices hnil : (walLive ((dH.map WalOpG.toM ++ os).drop 0)).filterMap (fun o => match o with
      | .snap m _ => if uint.nat m.Index' ≤ uint.nat (walLastHS (dH.map WalOpG.toM ++ os)).Commit'
          then some (m.Index', m.Term') else none
      | _ => none) = [] by
    unfold walValidSnaps
    simp only [↓reduceIte]
    erw [hnil]; rfl
  apply List.eq_nil_iff_forall_not_mem.2
  intro p hp
  obtain ⟨o, ho, hpo⟩ := List.mem_filterMap.1 hp
  have hmem : o ∈ dH.map WalOpG.toM ++ os := by
    have := walLive_sub _ o ho
    simpa using this
  cases o with
  | save _ _ => cases hpo
  | drop _ => cases hpo
  | snap m al =>
    dsimp only at hpo
    split at hpo
    case isFalse => cases hpo
    case isTrue hle =>
    rcases List.mem_append.1 hmem with h1 | h2
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h1
      have hzq : walZeroB q = false := by
        cases q with
        | save _ _ => cases hqe
        | snap _ _ => rfl
        | drop _ => cases hqe
      have : q ∈ walNzH dH := List.mem_filter.2 ⟨hq, by simp [hzq]⟩
      rw [hz] at this; cases this
    · obtain ⟨-, A, q, B, hH, -, hv⟩ := hos _ h2
      cases q with
      | save _ _ =>
        simp only [WalOpG.toM, normOp] at hv
        split at hv <;> simp [walOpVse] at hv
      | drop _ => simp [WalOpG.toM, normOp, walOpVse] at hv
      | snap m' al' =>
        simp only [WalOpG.toM, normOp, walOpVse] at hv
        injection hv with e1 e2
        subst e1; subst e2
        obtain ⟨hpos, hS⟩ := snapLone_savesLe hl hH
        have hpre : walNzH dH <+: walNzH H0 := by rw [hz]; exact List.nil_prefix
        have hc := scan_commit_le H0 dH os _ hS hpre hos
        omega

end pure

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalU

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section vseLone
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [inj : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `walHardU_vse_torn_lone` for any predicate of the error (p2-su-err). -/
theorem walHardU_vse_torn_loneErr (Er : GoInterface → IProp GF)
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := GF) walSrvMr)
    (ℓ : WalLoc) (lg : Loc) (dir : GoString) (hdir : dir = ℓ.dir)
    (a : WalA GF) (i : Nat) (m : Bool) (x : Option (List w8)) (γw : GName)
    (hok : ℓ.ok a) (_hne : letI := a.ext; Fs.FsNoErr) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        storeInv a γw ∗ Robust.walAreaInv a ∗ walAreaFreshAK a ℓ.dir ∗
        ghostVar (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
        ghostVar (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ∗
        WalFs.walTornI a.dir i ∗ WalFs.walPreLone a.W a.dir }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
     {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walAreaFreshAK a ℓ.dir ∗
        ghostVar (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
        ghostVar (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ∗
        (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) := by
  subst hdir
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hlg, #Hsi, #Hai, Hak, Hpin, Hhd, #Ht, #Hlone⟩ HΦ
  have hd : a.dir = ℓ.dir := hok.1
  rw [← hd]
  icases Robust.walAreaFreshAK_split a _ $$ Hak with ⟨Hfh, Hheld, Hakb⟩
  icases walAreaHeld_facts a 1 $$ Hheld with ⟨Hheld, %hfa⟩
  obtain ⟨hia, hca, hP⟩ := hfa
  ihave #Hlent := hardLent a γw i m x $$ Hsi
  ihave Hw : hardWt (GF := GF) γw i m x .handle $$ [Hpin Hhd]
  · iunfold hardWt; iframe Hpin Hhd
  wp_apply (EtcdGrove.Robust.wal.ValidSnapshotEntries.wp_filesLentErr Er hVSE walStoreUN
      (hardWt (GF := GF) γw i m x) (hardRows a γw i m x) hardRowsP
      lg a i walNoWriteD 1 .handle hia hca hP walStoreUN_sub_walAuMask
      (hardRows_unl a γw i m x .handle))
    $$ [Hfh Hheld Hw] as %sl %err ⟨Hfh, Hheld, Hw, %ox, %hox, Hout⟩
  · iframe Hfh Hheld Hw; iframe #
  iapply HΦ
  iunfold hardWt at Hw
  icases Hw with ⟨Hpin, Hhd⟩
  ihave Hak := Hakb $$ Hfh Hheld
  isplitl [Hak]
  · rw [hd]; iexact Hak
  iframe Hpin Hhd
  iunfold EtcdGrove.Robust.vseOutLErr at Hout
  icases Hout with (He | ⟨%hnil, %d, %ps, %hd', #Hsl, (Hsn | ⟨-, %H0, %os, #Hpre, %hos, #Hsn⟩)⟩)
  · ileft; iexact He
  · obtain ⟨d0, hox1, hnw⟩ := hox
    rw [hox1] at hd'
    cases hd'
    iright
    isplitr
    · ipureintro; exact hnil
    iexists ps, (walValidSnaps (d.H.map WalOpG.toM) d.cut)
    iframe Hsl Hsn
    ipureintro
    rw [walValidSnaps_of_noWrite hnw]
    exact ⟨by simp, rfl⟩
  · obtain ⟨d0, hox1, hnw⟩ := hox
    rw [hox1] at hd'
    cases hd'
    iunfold WalFs.walPreLone at Hlone
    ihave %hl := Hlone $$ %H0 Hpre
    obtain ⟨hz, hcut, -, -, -⟩ := hnw
    have hpin : ∀ o ∈ os, WalKeepR.tornRowPin d.H H0 o := by
      intro o ho
      obtain ⟨ht, q, -, A, B, hH, hp, hv⟩ := hos.2 o ho
      exact ⟨ht, A, q, B, hH, hp, hv⟩
    iright
    isplitr
    · ipureintro; exact hnil
    iexists ps, (walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut)
    iframe Hsl Hsn
    ipureintro
    rw [hcut, WalKeepR.scan_lone_zero H0 d.H os hz hl hpin]
    refine ⟨?_, rfl⟩
    unfold walValidSnaps; simp

/-- (I-W, I-F; W02) **`walHardU_vse_torn.law`'s triple, proved**:
`wp_filesLent` over `hardLent`/`hardRows_unl` (`walNoWriteD`), as `walHardU_vse_stop`; the torn arm's newest pair
by `scan_lone_zero` from the record. -/
theorem walHardU_vse_torn_lone
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    (ℓ : WalLoc) (lg : Loc) (dir : GoString) (hdir : dir = ℓ.dir)
    (a : WalA GF) (i : Nat) (m : Bool) (x : Option (List w8)) (γw : GName)
    (hok : ℓ.ok a) (_hne : letI := a.ext; Fs.FsNoErr) :
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        storeInv a γw ∗ Robust.walAreaInv a ∗ walAreaFreshAK a ℓ.dir ∗
        ghostVar (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
        ghostVar (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ∗
        WalFs.walTornI a.dir i ∗ WalFs.walPreLone a.W a.dir }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
     {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walAreaFreshAK a ℓ.dir ∗
        ghostVar (auxUOf γw).1 (1 : Qp).half (i, true, m, x) ∗
        ghostVar (auxOf γw).2.2.1 (1 : Qp).half (none : HandV) ∗
        (⌜err ≠ GoInterface.nil⌝ ∨
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }}) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ Hpre HΦ
  wp_apply (walHardU_vse_torn_loneErr errNe (by intros; exact wal.ValidSnapshotEntries.specErr_errNe hVSE) ℓ lg dir hdir a i m x γw hok _hne) $$ Hpre as %sl %err ⟨H1, H2, H3, Hr⟩
  iapply HΦ
  iframe H1 H2 H3
  icases Hr with (H | ⟨-, H⟩)
  · ileft; iexact H
  · iright; iexact H


/-- (W02 `hVseTorn`, #92) **`walHardU_vse_torn.law` holds** (`walHardU_vse_torn_lone`). -/
theorem walHardU_vse_torn_law_holds
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    (ℓ : WalLoc) : walHardU_vse_torn.law (GF := GF) ℓ :=
  fun lg dir hdir a i m x γw hok hne => walHardU_vse_torn_lone hVSE ℓ lg dir hdir a i m x γw hok hne

/-- `walHardU_vse_torn.lawErr` holds (p2-su-err). -/
theorem walHardU_vse_torn_lawErr_holds (Er : GoInterface → IProp GF)
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := GF) walSrvMr)
    (ℓ : WalLoc) : walHardU_vse_torn.lawErr (GF := GF) Er ℓ :=
  fun lg dir hdir a i m x γw hok hne => walHardU_vse_torn_loneErr Er hVSE ℓ lg dir hdir a i m x γw hok hne


end vseLone

end Perennial.EtcdGrove.etcd_dist.Skel.WalU
