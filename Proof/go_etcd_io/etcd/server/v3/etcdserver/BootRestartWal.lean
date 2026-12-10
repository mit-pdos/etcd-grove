/-
(bootstrap restart S5, 2026-12-03, eighth session; #34's restart plan, `notes/bootstrap-restart-s5.md`, step 16)
**`bootstrapWALFromSnapshot(cfg, backend)` in `bootstrap`'s restart, after `bootstrapBackend`**: the call reads the
backend's meta keys (`isMetaBackend`, with a reader's token) and raises the consistent index's raft term. `bootstrap`
holds `bootstrapBackend`'s rows (`bootBackendRowsR`: the persistent meta reads at the backend's names `#HbootM`, the
apply thread's half `Hthr` in a window state, the raft-term mirror `Hrt` at `0`) and the constructor's post
(`bootBackendNew`). So: a reader's slot (`metaSlot`: one `rdTok` of the constructor's slots and one `rdOpen` share of
the boot's open token) is borrowed (`bootBackendNew_metaSlot`), the meta reads gated at the apply thread's state
(`bootMetaAt_gate`), the view opened at the stored index (`pureMeta_open_le`, below the files' commit), the pair
predicate carried up from raft term `0` (`srvCIP_raiseBoot`, keepfix (c) step 2: a boot index to the files' term,
certified), the call made, and the
slot and the thread's half given back; the mirror is then at the files' term (`rtMax 0 t = t`), the rows at that term
(`bootBackendRowsRAt`). Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootMetaView
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWALFromSnapshot

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- (keepfix (c) step 2, T1′, coordinator-E #84 7582484398) **The restart's `SetRaftTerm(st.Term)` update of the
stored triple** (`bootstrapWALFromSnapshot.spec`'s, with the meta reader's resource lent, which holds the apply
thread's current names): from raft term 0 to the files' term `T`, a boot index `j` is at most the opened index
(`cur_bootIdx_le`), at most the files' commit `C` (`hle`), which `T` certifies (`HrtC`, T4's row); at `T = 0` the
boot case stays. -/
theorem srvCIP_raiseBoot (cl : Cluster) (γA : ApplyNames) (C T : w64) (hle : uint.nat γA.m0.1 ≤ uint.nat C)
    (X : IProp GF) (st : ApplyState) (Lk : TLink GF := TLink.triv) :
    inv applyN (consInv γA TRow.triv Lk) ⊢ (⌜C = W64 0⌝ ∨ □ srvRtCert cl C T) -∗
      (∀ j : w64, ∀ t : w64, iprop(X ∗ applyThread γA st) -∗
        (⌜j = W64 0⌝ ∨ □ srvCIP (GF := GF) cl γA.reg γA.dn j t (W64 0)) -∗
        |={⊤}=> ((⌜j = W64 0⌝ ∨ □ srvCIP cl γA.reg γA.dn j t (rtMax (W64 0) T)) ∗
          iprop(X ∗ applyThread γA st) ∗ iprop(True))) := by
  iintro #Hcons #HrtC %j %t ⟨Hsl, Hth⟩ HP
  icases HP with (%h0 | #HP)
  · imodintro
    iframe Hsl Hth
    ileft; ipureintro; exact h0
  iunfold srvCIP at HP
  icases HP with ⟨#Hp, (⟨%Hne, -⟩ | ⟨-, #Hbi⟩)⟩
  · exact absurd rfl Hne
  iunfold applyThread at Hth
  icases Hth with ⟨Hst, Hcu⟩
  imod (cur_bootIdx_le (Rw := TRow.triv) (Lk := Lk) γA j) $$ Hcons Hcu Hbi with ⟨Hcu, %Hj⟩
  ihave %Hpos := srvCIPair_pos cl j t $$ Hp
  imodintro
  isplitr [Hsl Hst Hcu]
  · iright
    iintro !>
    iunfold srvCIP
    iframe Hp
    rw [rtMax_zero_left]
    by_cases hT : T = W64 0
    · iright; iframe Hbi; ipureintro; exact hT
    ileft
    isplitr
    · ipureintro; exact hT
    icases HrtC with (%hC | #HC)
    · exfalso; rw [hC] at hle; word
    iapply srvRtCert_le cl j C T (by word) $$ HC
  iframe Hsl
  isplitl [Hst Hcu]
  · iunfold applyThread; iframe Hst Hcu
  itrivial

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **A reader's slot borrowed from the constructor's post** (one of its `rdSlotsN` reader tokens and one `rdOpen`
share of the boot's whole open token, `bOpen_one_shares`), given back by the wand. -/
theorem bootBackendNew_metaSlot (cl : Cluster) (N : Nat) (γA : ApplyNames) (d : mvcc.KBReal) (D : backend.Data)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) :
    bootBackendNew (GF := GF) cl N γA d D Ir ⊢
      metaSlot d.γB d.P d.be ∗ (metaSlot d.γB d.P d.be -∗ bootBackendNew cl N γA d D Ir) := by
  iintro Hn
  iunfold bootBackendNew at Hn
  iunfold backend.newPostK at Hn
  iunfold backend.newPostKM at Hn
  icases Hn with ⟨#HB, HSC, HK, HV, HH, HRB, HRd, HDl, HFk, HSr, HCl⟩
  iunfold bootLeft at HK
  icases HK with ⟨Hwb, HO⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HRd with ⟨HRd, Hslot⟩
  icases (backend.bOpen_one_shares d.γB).1 $$ HO with ⟨HOh, HOs⟩
  icases (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).1 $$ HOs with ⟨HOs, HO1⟩
  isplitl [Hslot HO1]
  · iunfold metaSlot
    isplitl [Hslot]
    · iexact Hslot
    · iexact HO1
  iintro Hm
  iunfold metaSlot at Hm
  icases Hm with ⟨Hslot, HO1⟩
  ihave HRd := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HRd Hslot]
  · isplitl [HRd]
    · iexact HRd
    · iexact Hslot
  ihave HOs := (backend.bigSepL_replicate_pred _ _ backend.rdSlotsN_pos).2 $$ [HOs HO1]
  · isplitl [HOs]
    · iexact HOs
    · iexact HO1
  ihave HO := (backend.bOpen_one_shares d.γB).2 $$ [HOh HOs]
  · isplitl [HOh]
    · iexact HOh
    · iexact HOs
  iunfold bootBackendNew
  iunfold backend.newPostK
  iunfold backend.newPostKM
  iframe HB HSC HV HH HRB HRd HDl HFk HSr HCl
  iunfold bootLeft
  iframe Hwb HO

/-- **The restart's WAL from the backend's snapshot** (see the file header). The snapshot `bootstrapBackend` returns
(its metadata at the files' base, any conf state), the files nothing purged and maybe torn (at their base pair,
`walFilesRT_walFilesSnapT`), the area's share (its facts: `walAreaHeld_facts`), the backend's rows and post, with
the stored index at most the files' commit: `bootstrapWALFromSnapshot.spec`'s post, the backend's rows with the
raft-term mirror at the files' term and the post back. -/
theorem bootRestart.walFromSnap_wp [inj : go.BasicIntoValInj]
    (hBW : bootstrapWALFromSnapshot.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bkl : Loc) (bk : bootstrappedBackend) (co : Option CSC)
    (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (γA : ApplyNames) (cil : Loc)
    (d : mvcc.KBReal) (cl : Cluster) (N : Nat) (Dn : backend.Data)
    (hf : cfg.ForceNewCluster' = false) (hns : cfg.UnsafeNoFsync' = false) (hdir : a.dir = cfg.DedicatedWALDir')
    (hdne : a.dir ≠ []) (hle : uint.nat γA.m0.1 ≤ uint.nat σ.hs.Commit') (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        -- (keepfix (c) step 2, T4's row) the files' hard state's term certifies its commit
        (⌜σ.hs.Commit' = W64 0⌝ ∨ □ srvRtCert cl σ.hs.Commit' σ.hs.Term') ∗
        bkl ↦ bk ∗ ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩ ∗
        walFilesRT a id cid σ Hs ∗ walAreaHeld a qp ∗
        bootBackendRowsR cfg bk γA cil d cl Lk ∗ bootBackendNew cl N γA d Dn Ir }}
      (App (App (Val (@! bootstrapWALFromSnapshot)) (Val #cfg)) (Val #bkl))
    {{ (bw w hp : Loc) (esl : GoSlice) (mp : Loc), RET (PairV #bw #(GoInterface.nil));
        bw ↦ bootstrappedWAL.mk cfg.Logger' true w hp esl bk.snapshot' mp ∗ bkl ↦ bk ∗
        ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩ ∗
        bootBackendRowsRAt cfg bk γA cil d cl σ.hs.Term' Lk ∗ bootBackendNew cl N γA d Dn Ir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)) ∗
        mp ↦ snapshotMetadata.mk id cid ∗ hsOpt hp σ.hs ∗
        ∃ (σr : StorContents) (esL : List Loc), walSrvP.hsIn hp σr.hs ∗ esl ↦*□ esL ∗
          WalFs.walEntsIn walSrvP esL σr.ents ∗ walReopened a inj id cid w σ Hs (basePair σ) σr ∗
          ⌜σr.hs = σ.hs ∧ σr.ents.map walEntUnwrap = σ.ents⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Hzap, #HrtC, Hbk, Hsnap, Hfiles, Harea, Hrows, Hnew⟩ HΦ
  icases walAreaHeld_facts a qp $$ Harea with ⟨Harea, %har⟩
  obtain ⟨hia, hca, hpf⟩ := har
  ihave Hfs := walFilesRT_walFilesSnapT a id cid σ Hs $$ Hfiles
  iunfold bootBackendRowsR at Hrows
  iNamed Hrows
  icases Hthr with ⟨%k, Hat, %hk, #Hsup⟩
  have hs : bootWinSt γA ⟨k, γA.m0.1, W64 0, false⟩ := ⟨rfl, hk.symm⟩
  ihave #Hmb := bootMetaAt_gate γA d.γB d.P d.be bk.be' ⟨k, γA.m0.1, W64 0, false⟩ hs (Lk := Lk) $$ Hcons HbootM
  ihave #Hopen := pureMeta_open_le (GF := GF) γA.m0 σ.hs.Commit' hle (⊤ \ ↑applyN)
  -- (keepfix (c) step 2, T1′) the stored triple to the files' term (`srvCIP_raiseBoot`)
  ihave Hmono := srvCIP_raiseBoot (Lk := Lk) cl γA σ.hs.Commit' σ.hs.Term' hle (metaSlot d.γB d.P d.be)
    ⟨k, γA.m0.1, W64 0, false⟩ $$ Hcons HrtC
  icases bootBackendNew_metaSlot cl N γA d Dn Ir $$ Hnew with ⟨Hslot, Hback⟩
  have hpair : snapPairOf (Option.map SnapC.model
      (some (⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩ : SnapC))) = basePair σ := rfl
  wp_apply (hBW cfg bkl (DFrac.own 1) bk (DFrac.own 1)
      (some ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩) a id cid σ Hs qp (⊤ \ ↑applyN)
      (pureMeta γA.m0) iprop(metaSlot d.γB d.P d.be ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
      iprop(iprop(token γA.pend ∗ metaSlot d.γB d.P d.be) ∗ applyThread γA ⟨k, γA.m0.1, W64 0, false⟩)
      cil γA.ci (srvCIP cl γA.reg γA.dn) (W64 0) iprop(True) hf hns hdir hdne hia hca hpf Hci)
    $$ [Hbk Hsnap Hfs Harea Hslot Hat Hrt Hmono]
    as %bw %w %hp %esl %mp ⟨Hbw, Hbk, Hsnap, ⟨Hslot, Hat⟩, Hrt, -, Hpr, Hmp, Hhs, Hrest⟩
  · rw [hpair]
    simp only [snapOptCC]
    iframe Hbk Hsnap Hfs Harea Hslot Hat Hrt
    iframe Hzap Hmb Hopen HisCI Hmono
  ihave Hnew := Hback $$ Hslot
  ihave Hrt : ciRaftTerm γA.ci σ.hs.Term' $$ [Hrt]
  · rw [rtMax_zero_left]; iexact Hrt
  iapply HΦ
  isplitl [Hbw]
  · iexact Hbw
  isplitl [Hbk]
  · iexact Hbk
  isplitl [Hsnap]
  · simp only [snapOptCC]; iexact Hsnap
  isplitl [Hat Hrt Happ Hown HmetaB Hlate Hpath]
  · iunfold bootBackendRowsRAt
    isplitr
    · ipureintro; exact Hci
    iframe HisCI HbtEnd Hcons Hbh Happ Hown Hrt HmetaB HbootM HmetaSnap HhkAt Hlate Hpath Hbfile
    isplitl [Hat]
    · iexists k
      iframe Hat Hsup
      ipureintro; exact hk
    isplitr
    · ipureintro; exact HγB
    ipureintro; exact Hbe
  isplitl [Hnew]
  · iexact Hnew
  isplitl [Hpr]
  · iexact Hpr
  isplitl [Hmp]
  · iexact Hmp
  isplitl [Hhs]
  · iexact Hhs
  rw [hpair]
  iExactEq Hrest
  rfl

end spec

end EtcdGrove
end Perennial
