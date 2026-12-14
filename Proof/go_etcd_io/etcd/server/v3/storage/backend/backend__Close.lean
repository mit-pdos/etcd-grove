/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/backend__Close.lean`.
Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Close
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import Spec.go_etcd_io.bbolt.DB__Close
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.GuardedSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend backend go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [go_etcd_io.bbolt.Assumptions] [go_uber_org.zap.Assumptions] [_root_.Perennial.time.Assumptions]

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (S3e) bbolt's `DB.Close.spec` at `caller` in the backend's vocabulary, at `theFs` (until then the
`_kv` spec `DB.Close_kv`): no error (`Close`'s error case is `¬ FsNoErr`, which `theFs`'s
`FsNoErrAll` refutes); the file it gives back (`fileHoldsM`, S3g), at the inode the database kept
(`dbRestF`): `bClosed` (S5; until then, with the claim the database kept, `fileHolds`). -/
private theorem bbolt.kvGlue_DB__Close
    (h :
      bbolt.DB.Close.spec (GF := GF) (hG := hG)) :
  ∀ (db : Loc) (γ : DBNames) (D : backend.Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ isDB db γ ∗ ownDB db γ D ∗ dbHalf γ D }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ backend.bClosed γ D }} := by
  intro db γ D
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.isDB, onFs_none hfs]
    iintro %Φ ⟨-, H, -⟩ HΦ
    iexfalso; iexact H
  · have h' := h
    simp only [backend.bClosed, backend.ownDB, backend.dbHalf, backend.isDB, onFs_some hfs]
    obtain ⟨Sio, hino, hpath', hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErr := Fs.fsNoErr_of Sio hino hpath'
    iintro %Φ ⟨-, #Hdb, ⟨-, Hst, Hrest⟩, Hh⟩ HΦ
    -- (backend-snapshot B1) the batch lock's half and the commit invariant's, the whole
    ihave Hst := (backend.boltState_halves γ D).2 $$ [Hst Hh]
    · iframe Hst Hh
    unfold dbRestF
    icases Hrest with ⟨%i, #Hino, Hcl, -⟩
    have h2 := h' (bbolt.CloseHold.caller false) db γ i D
    simp only [bbolt.closeHold, bbolt.closeGot, bbolt.closeErr, Bool.false_eq_true, ↓reduceIte] at h2
    wp_apply h2 $$ [$Hdb $Hino $Hst $Hcl] as %err Hres
    icases Hres with (⟨%He, Hf⟩ | %Hbad)
    rotate_left
    · exact absurd hne Hbad
    iapply HΦ
    isplitr
    · ipureintro; exact He
    iexists i
    iframe Hino Hf

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1 (β)) bbolt's crash-mode `DB.Close.spec` (W5: at `inv true (recClosed γ)`) in the backend's vocabulary: the stopped crash backend's
database closed with the record's token (`recTok`, from the stop's escrow), its commit invariant (which keeps
the record beside `bStopped` and the token's other half) and the tag's inode (the record's file is the database's):
the update takes the record out of the invariant, the durable file in its place (K-20: the file stays in the
invariant, the closer gets the inode) and the token's halves discarded at `true` (T1, 2026-12-05: `recClosed γ`,
beside the inode in `bClosedM`). -/
private theorem bbolt.kvGlue_DB__CloseK
    (h : bbolt.DB.Close.spec (GF := GF) (hG := hG)) :
  ∀ (db : Loc) (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) (path : GoString) (C : backend.Data), γ.db.ns = dbNs path →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ isDB db γ.db ∗ ownDB db γ.db C ∗
      cmtInvKcH γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗ recTok γ ∗ tagIno γ.db (some i0) ∗ £ 1 }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ bClosedM γ (some i0) C }} := by
  intro db γ P W Pk Pkh Pr Hk i0 KB IC Out gic gout γt path C hns
  have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑γ.db.ns := by rw [hns]; exact cmtN_dbNs path
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [backend.isDB, onFs_none hfs]
    iintro %Φ ⟨-, H, -⟩ HΦ
    iexfalso; iexact H
  · simp only [bClosedM, tagIno, backend.ownDB, backend.isDB, onFs_some hfs]
    obtain ⟨Sio, hino, hpath', hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErr := Fs.fsNoErr_of Sio hino hpath'
    iintro %Φ ⟨-, #Hdb, ⟨-, Hst, Hrest⟩, #Hinv, Htok, #Hino0, Hlc⟩ HΦ
    unfold dbRestF
    icases Hrest with ⟨%i, #Hino, Hcl, -⟩
    ihave %hi := bbolt.boltIno_agree γ.db i i0 $$ [Hino Hino0]
    · iframe Hino Hino0
    subst hi
    -- the update, through the commit invariant: the stopped backend's record, the token back
    ihave Hau : iprop(notCrashed -∗ AU <{ ∃∃ (Dl Dn : Data), ▷ bbolt.boltCrashRec γ.db i Dl Dn }> @ ⊤ \ ↑γ.db.ns, ∅
        <{ ⌜Dn = C⌝ ∗ bbolt.fileHoldsMDurC i C, COMM notCrashed ∗ recClosedAt γ C }>) $$ [Htok]
    · iintro Hnc
      iauintro
      unfold atomic_acc
      iunfold cmtInvKcH at Hinv
      icases Hinv with ⟨-, -, -, -, -, -, #HlastInv⟩
      iunfold cmtInvLastR at HlastInv
      icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
      iinv Hinv with Hb Hclose <;> try exact hE
      imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
      iunfold cmtBodyLast at Hb
      icases Hb with (⟨%Dc, %Dl, -, -, -, -, -, >Hct⟩ | ⟨#Hst, Hb⟩)
      · iexfalso
        iapply recTok_recTokF γ
        iframe Htok Hct
      icases Hb with (⟨%Dl, %Dn, Hrec, HK, >Htk2⟩ | ⟨%Dc, >#Hra, -⟩)
      rotate_left
      · iexfalso
        iapply recTok_recClosed γ
        iframe Htok
        iapply recClosed_of_at γ Dc $$ Hra
      isimp only [dbCrashKeep, onFs_some hfs] at Hrec
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hcl
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists Dl, Dn
      iframe Hrec
      isplit
      · -- abort: the record back
        iintro Hrec
        imod Hcl with -
        imod Hclose $$ [Hrec HK Htk2] with -
        · inext
          ileft
          iunfold cmtBodyLast
          iright
          iframe Hst
          ileft
          iexists Dl, Dn
          isimp only [dbCrashKeep, onFs_some hfs]
          iframe Hrec HK Htk2
        imodintro
        iframe Hnc Htok
      · -- commit: the record taken; the token's halves joined, flipped and discarded (T1: `recClosed`), the
        -- payload and the durable file in its place
        iintro ⟨%hD, Hf⟩
        subst hD
        imod Hcl with -
        imod recTok_closeAt γ Dn $$ [$Htok $Htk2] with #Hrc
        imod Hclose $$ [HK Hf] with -
        · inext
          ileft
          iunfold cmtBodyLast
          iright
          iframe Hst
          iright
          iexists Dn
          iframe Hrc
          ileft
          iexists Dl
          isimp only [dbFileDurC, onFs_some hfs]
          iframe Hf HK
        imodintro
        iframe Hnc Hrc
    have h' := h (bbolt.CloseHold.inv true iprop(recClosedAt γ C)) db γ.db i C
    simp only [bbolt.closeHold, bbolt.closeGot, bbolt.closeErr, bbolt.ncAU] at h'
    wp_apply h' $$ [$Hdb $Hino $Hst $Hcl $Hau] as %err Hres
    icases Hres with (⟨%He, Hrc⟩ | %Hbad)
    rotate_left
    · exact absurd hne Hbad
    iapply HΦ
    isplitr
    · ipureintro; exact He
    iframe Hino Hrc

theorem backend.backend.Close.wp_proofG
    (hClose :
      bbolt.DB.Close.spec (GF := GF) (hG := hG)) :
    backend.backend.Close.specG (GF := GF) (hG := hG) := by
  have hCloseC := bbolt.kvGlue_DB__CloseK hClose
  replace hClose := bbolt.kvGlue_DB__Close hClose
  intro G γ P W Pk Pkh Sv Pr Hk b X Y tg
  wp_start as ⟨#HbS, #Hsc, Ho, HX, #Hreq⟩
  ihave #Hb := isBackendSG_isBackendG G γ P W Pk Pkh Sv b Pr $$ HbS
  icases isBackendG_b G γ P W Pk b Pr $$ Hb with
    ⟨%t, %rt, %db, %lg, #Ht, #Hrt, #Hlg, #Hlgn, #Hmi, #Hbe, #Hm, #Hrg, #Hmug, #Hisdb, #Hci, %HP⟩
  unfold isStopChansMG isStopChansAtMG
  icases Hsc with ⟨%sc, %dc, %γsc, %γdc, #Hscf, #Hdcf, #Hscb, #Hdcb, #Hinv, #Htg0⟩
  ihave #Hdcc := ownBroadcastChan_is_chan _ _ _ _ $$ Hdcb
  wp_auto
  wp_apply (lc := 2) wp_with_defer as %defer defer
  imod (stop_takeG G γ P W Pk Pkh Sv b sc γsc Pr X Y) $$ [$Hinv $Ho $HX $Hreq $HbS $Hlc1] with ⟨Hpend, #Hq, Hclaim, Hrq⟩
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc2 Hpend with Hpend
  wp_apply (wp_broadcast_chan_close (ty := go.GoType.ChannelType go.ChanDir.sendrecv (go.GoType.StructType []))
    sc γsc (stopQ γ)) $$ [$Hpend $Hq] as -
  wp_apply_core chan.wp_receive (V := Unit) dc γdc $$ Hdcc
  iintro ⟨Hlc1, Hlc2, Hlc3, Hlc4⟩
  iapply broadcast_chan_receive _ _ _ _ _ $$ Hdcb
  iintro ⟨#Hesc, -⟩
  icases isBackendG_dbFile G γ P W Pk b Pr $$ Hb with ⟨%db2, %path, #Hmug2, #Hisdb2, #Hdbat, #Hfile⟩
  iunfold bDoneEscM at Hesc
  imod (bDoneEscX_takeG G γ P W Pk (bDBOutM γ P W Pk tg) b sc γsc Pr) $$ Hesc Hinv Hq Hclaim Hlc1 Hlc2
    with ⟨Hout, %Y', Hrq', HY'⟩
  ihave #Heq := saved_prop_agree γ.rq _ _ Y Y' $$ Hrq Hrq'
  ihave HY : ▷ Y $$ [HY']
  · inext
    ihave Hiff := internalEq_iff _ _ $$ Heq
    icases Hiff with ⟨-, Hiff⟩
    iapply Hiff $$ HY'
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc3 HY with HY
  iunfold bDBOutM at Hout
  iunfold bDBOutGM at Hout
  iunfold bDBOutGX at Hout
  icases Hout with ⟨⟨%db', %C, #Hbdb, Hown, Hhalf, Hg⟩, HW, HPk⟩
  ihave Hsv := bStopG_view γ P W Pk C $$ [$Hg $HW $HPk]
  iunfold bDB at Hbdb
  icases Hbdb with ⟨%path', #Hdbat'⟩
  ihave %Hag := bDBAt_agree γ db' db2 path' path $$ [Hdbat' Hdbat]
  · iframe Hdbat' Hdbat
  obtain ⟨rfl, rfl⟩ := Hag
  wp_auto
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmug2] as ⟨Hwl, Hdbp⟩
  cases tg with
  | none =>
    iunfold stopOutM at Hhalf
    wp_apply (hClose db' γ.db C) $$ [$Hisdb2 $Hown $Hhalf] as %err ⟨%He, Hf⟩
    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hwl $Hdbp]
    iapply HΦ
    iframe HY
    iexists C
    iframe Hsv
    ileft; iframe %He
    unfold bClosedM
    iframe Hf
  | some i0 =>
    iunfold stopOutM at Hhalf
    icases isBackendG_cmtInvE G γ P W Pk b Pr $$ Hb with ⟨⟨%Pkh', %Hk', %md, #Hcmt, #Htag⟩, %path2, %hns⟩
    ihave %Htg := bModeTag_agree γ md.tagOf (some i0) $$ [Htag Htg0]
    · iframe Htag Htg0
    cases md with
    | plain => simp [BMode.tagOf] at Htg
    | crash i0' KB IC Out gic gout γt hh hKBt =>
      simp only [BMode.tagOf, Option.some.injEq] at Htg
      subst Htg
      iunfold cmtInvMH at Hcmt
      iunfold bModeTag at Htg0
      icases Htg0 with ⟨%gm, %gc, %gt, %gk, %gic', %gout', -, -, #Hti⟩
      wp_apply (hCloseC db' γ P W Pk Pkh' Pr Hk' _ KB IC Out gic gout γt path2 C hns) $$ [$Hisdb2 $Hown $Hcmt $Hhalf $Hti $Hlc4]
        as %err ⟨%He, Hf⟩
      wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hwl $Hdbp]
      iapply HΦ
      iframe HY
      iexists C
      iframe Hsv
      ileft; iframe %He
      iexact Hf

theorem backend.backend.Close.wp_proof
    (hClose :
      bbolt.DB.Close.spec (GF := GF) (hG := hG)) :
    backend.backend.Close.spec (GF := GF) (hG := hG) := by
  intro γ P W Pk Pkh Sv Pr Hk b X Y tg
  iintro %Φ ⟨#Hpkg, #HbS, #Hsc, Ho, HX, #Hreq⟩ HΦ
  iapply (backend.backend.Close.wp_proofG hClose (fun _ => iprop(True)) γ P W Pk Pkh Sv Pr Hk b X Y tg)
    $$ [Ho HX] HΦ
  iframe Hpkg Ho HX
  isplitr
  · iapply isBackendSG_of_true $$ HbS
  isplitr
  · iapply isStopChansMG_intro (fun _ => iprop(True)) γ P W Pk b tg Pr $$ Hsc
    iintro !> %_; itrivial
  · iapply commitReqG_intro (fun _ => iprop(True)) γ P Pk Pkh Sv b X Y Pr Hk $$ Hreq
    iintro !> %_; itrivial

end proof

end EtcdGrove
end Perennial
