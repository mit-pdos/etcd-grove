/- Lean-first (no Rocq counterpart).

**`wal.ValidSnapshotEntries` on `WalU.walHardU`** (I-W, I-F; for `walU.backendHard.spec` at `FDB`, over `z4-t1-oh`'s
`WalU.walHardU_lend` / `hardLent` / `hardRows_unl`):

* `walValidSnaps_of_noWrite`: any `walNoWriteD d` (no non-zero WAL ops, `d.cut = 0`) has
  `walValidSnaps (d.H.map WalOpG.toM) d.cut = [(W64 0, W64 0)]` and `walNewestPair = some (W64 0, W64 0)`.
* `walHardU_vse_stop`: on `walHardStopU` (`WalFs.walDecStopI`), `wal.ValidSnapshotEntries.wp_filesLent` over
  `hardLent` and `hardRows_unl` refutes the torn arm via `WalFs.walTornI_not_hard` and returns `[(W64 0, W64 0)]`
  with **zero open laws**.
* `walHardU_vse_torn.law`: open law (hypothesis, never an axiom; twin of `tornLawF.law`) for the `WalFs.walTornI` arm
  on `walHardU`'s lent rows: `ValidSnapshotEntries` errs or returns a snapshot list whose newest pair is `(0, 0)`.
* `walHardU_vse`: combines both arms on `walHardU ℓ γw`, giving `walHardU ℓ γw` back and either an error or
  `snaps` with `walNewestPair snaps = some (W64 0, W64 0)`.

Defs tier: every callee spec is a hypothesis. -/
module

public import Spec.errors.ErrOf
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUHardLent
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalRestartVse

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel
namespace WalU

open Iris Iris.BI Iris.ProofMode Fs go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- (I-W) **A WAL that wrote nothing (`walNoWriteD d`) has only the genesis snapshot pair `(0, 0)`** in
`walValidSnaps`: every op in `d.H` satisfies `walZeroB` (hence is not a `.snap`), and `d.cut = 0`. -/
theorem walValidSnaps_of_noWrite {d : WalDur} (h : walNoWriteD d) :
    walValidSnaps (d.H.map WalOpG.toM) d.cut = [(W64 0, W64 0)] := by
  obtain ⟨hnz, hcut, -, -, -⟩ := h
  unfold walValidSnaps
  rw [hcut]
  simp only [↓reduceIte, List.drop_zero]
  refine Eq.trans (congrArg ([(W64 0, W64 0)] ++ ·) ?_) rfl
  apply List.eq_nil_iff_forall_not_mem.2
  intro p hp
  rw [List.mem_filterMap] at hp
  obtain ⟨o, ho, hpo⟩ := hp
  have hm : o ∈ d.H.map WalOpG.toM := walLive_sub _ o ho
  rw [List.mem_map] at hm
  obtain ⟨og, hog, rfl⟩ := hm
  have hz : WalFs.walZeroB og = true := by
    unfold WalFs.walNzH at hnz
    have h1 := List.filter_eq_nil_iff.mp hnz og hog
    simpa using h1
  cases og with
  | save hs es =>
    simp [WalOpG.toM] at hpo
  | snap m al =>
    simp [WalFs.walZeroB] at hz
  | drop hs =>
    simp [WalFs.walZeroB] at hz

/-- (I-W) The newest snapshot pair of `walNoWriteD d` is `(0, 0)`. -/
theorem walNewestPair_of_noWrite {d : WalDur} (h : walNoWriteD d) :
    walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) = some (W64 0, W64 0) := by
  rw [walValidSnaps_of_noWrite h]; rfl

end pure

section vse
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [inj : go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `walHardU_vse_stop` for any predicate of the error (p2-su-err). -/
theorem walHardU_vse_stopErr (Er : GoInterface → IProp GF)
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := GF) walSrvMr)
    (ℓ : WalLoc) (lg : Loc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walHardStopU ℓ γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walHardStopU ℓ γw ∗
        (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }} := by
  subst hdir
  iintro %Φ ⟨#Hpkg, #Hlg, Hh⟩ HΦ
  iunfold walHardStopU at Hh
  icases Hh with ⟨%a, %i, %m, %x, %hp, #Hsi, #Hai, Hak, Hpin, Hhd, #Hds⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  have hd : a.dir = ℓ.dir := hp.1.1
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
  isplitl [Hak Hpin Hhd]
  · iunfold walHardStopU
    iexists a, i, m, x
    rw [← hd]
    iframe Hsi Hai Hak Hpin Hhd Hds
    ipureintro; exact hp
  iunfold EtcdGrove.Robust.vseOutLErr at Hout
  icases Hout with (He | ⟨%hnil, %d, %ps, %hd', #Hsl, (Hsn | ⟨#Ht, -⟩)⟩)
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
  · iexfalso
    icases WalFs.walTornI_not_hard a.dir i $$ Ht with #Hnh
    iapply Hnh $$ Hds

/-- (I-W, I-F) **`wal.ValidSnapshotEntries(lg, dir)` on `walHardStopU`** (zero open laws): `walDecStopI` refutes
`walTornI` via `WalFs.walTornI_not_hard`, so `wp_filesLent` over `hardLent` and `hardRows_unl` (`walNoWriteD`) yields
`[(W64 0, W64 0)]` (or an error) and returns `walHardStopU` intact. -/
theorem walHardU_vse_stop
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    (ℓ : WalLoc) (lg : Loc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walHardStopU ℓ γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walHardStopU ℓ γw ∗
        (⌜err ≠ GoInterface.nil⌝ ∨
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }} := by
  iintro %Φ Hpre HΦ
  wp_apply (walHardU_vse_stopErr errNe (by intros; exact wal.ValidSnapshotEntries.specErr_errNe hVSE) ℓ lg dir hdir γw) $$ Hpre as %sl %err ⟨H1, Hr⟩
  iapply HΦ
  iframe H1
  icases Hr with (H | ⟨-, H⟩)
  · ileft; iexact H
  · iright; iexact H

/-- (I-W, I-F) **OPEN LAW (hypothesis, never an axiom): `wal.ValidSnapshotEntries` on `walHardU`'s torn arm**
(the `WalU` twin of `wal.ValidSnapshotEntries.tornLawF.law`): on a torn blank first-start WAL (`walHardU` with
`WalFs.walTornI`), `ValidSnapshotEntries` errs or returns a non-empty snapshot list whose newest pair is `(0, 0)`.
(W02 `hVseTorn`, #92; ledger 2026-12-14 "I-W · W02") Given the pre-crash histories' shape (`WalFs.walPreLone`, which
`walHardU`'s torn witness carries); proved, `WalUHardVseLone.walHardU_vse_torn_law_holds`. -/
abbrev walHardU_vse_torn.law (ℓ : WalLoc) : Prop :=
  ∀ (lg : Loc) (dir : GoString), dir = ℓ.dir →
  ∀ (a : WalA GF) (i : Nat) (m : Bool) (x : Option (List w8)) (γw : GName),
  ℓ.ok a → (letI := a.ext; Fs.FsNoErr) →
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
          ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }})

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `spec` (p2-su-err). -/
abbrev walHardU_vse_torn.lawErr (Er : GoInterface → IProp GF) (ℓ : WalLoc) : Prop :=
  ∀ (lg : Loc) (dir : GoString), dir = ℓ.dir →
  ∀ (a : WalA GF) (i : Nat) (m : Bool) (x : Option (List w8)) (γw : GName),
  ℓ.ok a → (letI := a.ext; Fs.FsNoErr) →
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
          ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }})

/-- At `errNe`: from `law`. -/
theorem walHardU_vse_torn.lawErr_errNe {ℓ : WalLoc} (h : walHardU_vse_torn.law (GF := GF) ℓ) :
    walHardU_vse_torn.lawErr (GF := GF) errNe ℓ := by
  intro lg dir hd a i m x γw h1 h2
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ Hpre HΦ
  wp_apply (h lg dir hd a i m x γw h1 h2) $$ Hpre as %sl %err ⟨H1, H2, H3, Hr⟩
  iapply HΦ
  iframe H1 H2 H3
  cases err with
  | ok ei => ileft; ipureintro; intro h; cases h
  | nil =>
    icases Hr with (%h | H)
    · exact absurd rfl h
    · iright; iframe H; ipureintro; rfl


/-- `walHardU_vse` for any predicate of the error (p2-su-err). -/
theorem walHardU_vseErr (Er : GoInterface → IProp GF)
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.specErr Er (GF := GF) walSrvMr)
    (ℓ : WalLoc) (hTorn : walHardU_vse_torn.lawErr (GF := GF) Er ℓ)
    (lg : Loc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walHardU ℓ γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walHardU ℓ γw ∗
        (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }} := by
  iintro %Φ ⟨#Hpkg, #Hlg, Hh⟩ HΦ
  iunfold walHardU at Hh
  icases Hh with ⟨%a, %i, %m, %x, %hp, #Hsi, #Hai, Hak, Hpin, Hhd, #Hwit, #Hlo⟩
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  icases Hwit with (#Ht | #Hds)
  · ihave #Hl := Hlo $$ Ht
    wp_apply (hTorn lg dir hdir a i m x γw hp.1 hp.2) $$ [Hak Hpin Hhd] as %sl %err ⟨Hak, Hpin, Hhd, Hres⟩
    · iframe Hak Hpin Hhd; iframe #
    iapply HΦ
    iframe Hres
    iunfold walHardU
    iexists a, i, m, x
    iframe Hsi Hai Hak Hpin Hhd Hlo
    isplitr; · ipureintro; exact hp
    ileft; iexact Ht
  · wp_apply (walHardU_vse_stopErr Er hVSE ℓ lg dir hdir γw) $$ [Hak Hpin Hhd] as %sl %err ⟨Hs, Hres⟩
    · isplitr; · iexact Hlg
      iunfold walHardStopU
      iexists a, i, m, x
      iframe Hsi Hai Hak Hpin Hhd Hds
      ipureintro; exact hp
    iapply HΦ
    iframe Hres
    iunfold walHardStopU at Hs
    icases Hs with ⟨%a', %i', %m', %x', %hp', #Hsi', #Hai', Hak', Hpin', Hhd', #Hds'⟩
    iunfold walHardU
    iexists a', i', m', x'
    iframe Hsi' Hai' Hak' Hpin' Hhd'
    isplitr; · ipureintro; exact hp'
    isplitr; · iright; iexact Hds'
    letI := a'.ext; letI := a'.semOk; letI := a'.has; letI := a'.W
    iintro !> #Ht'
    iexfalso
    icases WalFs.walTornI_not_hard _ _ $$ Ht' with #Hnh
    iapply Hnh $$ Hds'

/-- (I-W, I-F) **`wal.ValidSnapshotEntries(lg, dir)` on `WalU.walHardU`**: discharges the hard-stop arm
(`WalFs.walDecStopI`) with zero open laws (`walHardU_vse_stop`) and the torn arm (`WalFs.walTornI`) via
`walHardU_vse_torn.law`, returning `walHardU ℓ γw` and either an error or `snaps` with
`walNewestPair snaps = some (W64 0, W64 0)`. -/
theorem walHardU_vse
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr)
    (ℓ : WalLoc) (hTorn : walHardU_vse_torn.law (GF := GF) ℓ)
    (lg : Loc) (dir : GoString) (hdir : dir = ℓ.dir) (γw : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walHardU ℓ γw }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #lg)) (Val #dir))
    {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
        walHardU ℓ γw ∗
        (⌜err ≠ GoInterface.nil⌝ ∨
          ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
            ⌜snaps ≠ [] ∧ walNewestPair snaps = some (W64 0, W64 0)⌝) }} := by
  iintro %Φ Hpre HΦ
  wp_apply (walHardU_vseErr errNe (by intros; exact wal.ValidSnapshotEntries.specErr_errNe hVSE) ℓ (walHardU_vse_torn.lawErr_errNe hTorn) lg dir hdir γw) $$ Hpre as %sl %err ⟨H1, Hr⟩
  iapply HΦ
  iframe H1
  icases Hr with (H | ⟨-, H⟩)
  · ileft; iexact H
  · iright; iexact H

end vse

end WalU
end Skel
end etcd_dist
end EtcdGrove
end Perennial
