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
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CommitK
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DefragClo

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
  ∀ (db : Loc) (γ : BNames) (γL : GName) (nm : DBNames) (D : backend.Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ownDBN db γ.db nm D ∗ dbHalf γ.db D ∗
      dfInv γ γL ∗ bStopped γ }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ backend.bClosed γ.db D }} := by
  intro db γ γL nm D
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · iintro %Φ ⟨-, Hown, -⟩ HΦ
    iunfold ownDBN at Hown
    icases Hown with ⟨%gd, -, -, -, H⟩
    isimp only [onFs_none hfs] at H
    iexfalso; iexact H
  · have h' := h
    simp only [backend.bClosed, onFs_some hfs]
    obtain ⟨Sio, hino, hpath', hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErr := Fs.fsNoErr_of Sio hino hpath'
    iintro %Φ ⟨-, Hown, Hh, #Hdfi, #Hstp⟩ HΦ
    iunfold ownDBN at Hown
    icases Hown with ⟨%gd, Hgc, #Ha, %hg, Hown⟩
    isimp only [onFs_some hfs] at Hown
    icases Hown with ⟨Hst, Hrest⟩
    obtain ⟨hg1, hg2⟩ := hg
    subst hg2
    icases dbHalf_agree γ.db gd _ D $$ [$Hgc $Hh] with ⟨Hgc, Hh, -⟩
    ihave #Hdb : bbolt.isBolt db gd.names $$ []
    · iunfold genAt at Ha
      icases Ha with ⟨-, -, H⟩
      isimp only [onFs_some hfs] at H
      rw [← hg1]; iexact H
    -- (backend-snapshot B1) the batch lock's half and the commit invariant's, the whole
    ihave Hst := (backend.boltState_halves gd.names D).2 $$ [Hst Hh]
    · iframe Hst Hh
    iunfold dbRestF at Hrest
    icases Hrest with ⟨%i, Hic, #Hino, Hcl, -, -, %X, Hsw⟩
    -- (gap 6) the closer's other half, from `dfInv` (the backend stopped)
    imod df_close γ γL _ gd X $$ [$Hdfi $Hstp $Hgc $Hsw] with ⟨-, Hclo⟩
    isimp only [onFs_some hfs] at Hclo
    ihave Hcl := (bbolt.boltCloser_halves gd.names).2 $$ [$Hcl $Hclo]
    have h2 := h' (bbolt.CloseHold.caller false) db gd.names i D
    simp only [bbolt.closeTok, bbolt.closeHold, bbolt.closeGot, bbolt.closeErr, Bool.false_eq_true, ↓reduceIte] at h2
    wp_apply h2 $$ [$Hdb $Hino $Hst $Hcl] as %err ⟨-, Hres⟩
    icases Hres with (⟨%He, Hf⟩ | %Hbad)
    rotate_left
    · exact absurd hne Hbad
    iapply HΦ
    isplitr
    · ipureintro; exact He
    iexists i
    iframe Hic Hf

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt backend Fs in
/-- (G1 (β)) bbolt's crash-mode `DB.Close.spec` (W5: at `inv true (recClosed γ)`) in the backend's vocabulary: the stopped crash backend's
database closed with the record's token (`recTok`, from the stop's escrow), its commit invariant (which keeps
the record beside `bStopped` and the token's other half) and (#92 landing 2b-2 stage 1: no longer the tag's inode):
the update takes the record out of the invariant, the durable file in its place (K-20: the file stays in the
invariant, the closer gets the inode) and the token's halves discarded at `true` (T1, 2026-12-05: `recClosed γ`,
beside the inode in `bClosedM`). -/
private theorem bbolt.kvGlue_DB__CloseK
    (h : bbolt.DB.Close.spec (GF := GF) (hG := hG)) :
  ∀ (db : Loc) (γ : BNames) (γL : GName) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF) (i0 : Fs.Ino) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) (gic gout : GName) (γt : GName) (path : GoString)
    (nm : DBNames) (C : backend.Data), γ.db.ns = dbNs path →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.bbolt ∗ ownDBN db γ.db nm C ∗
      cmtInvKcH γ P W Pk Pkh Pr KB IC Out gic gout γt Hk ∗ recTok γ ∗ £ 1 ∗
      dfInv γ γL }}
    (App (Val (db @!! go.GoType.PointerType go_etcd_io.bbolt.DB.ty @!! go!"Close")) (Val #()))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ bClosedM γ (some i0) C }} := by
  intro db γ γL P W Pk Pkh Pr Hk i0 KB IC Out gic gout γt path nm C hns
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · iintro %Φ ⟨-, Hown, -⟩ HΦ
    iunfold ownDBN at Hown
    icases Hown with ⟨%gd, -, -, -, H⟩
    isimp only [onFs_none hfs] at H
    iexfalso; iexact H
  · simp only [bClosedM, onFs_some hfs]
    obtain ⟨Sio, hino, hpath', hs1, hs2⟩ := nex.ok
    have hne : Fs.FsNoErr := Fs.fsNoErr_of Sio hino hpath'
    iintro %Φ ⟨-, Hown, #Hinv, Htok, Hlc, #Hdfi⟩ HΦ
    iunfold ownDBN at Hown
    icases Hown with ⟨%gd, Hgc, #Ha, %hg, Hown⟩
    isimp only [onFs_some hfs] at Hown
    icases Hown with ⟨Hst, Hrest⟩
    obtain ⟨hg1, hg2⟩ := hg
    subst hg2
    icases genAt_facts γ.db gd.k gd $$ Ha with %hf
    have hE : (↑cmtN : CoPset) ⊆ ⊤ \ ↑gd.names.ns := by rw [hf.2.1, hns]; exact cmtN_dbNs path
    ihave #Hdb : bbolt.isBolt db gd.names $$ []
    · iunfold genAt at Ha
      icases Ha with ⟨-, -, H⟩
      isimp only [onFs_some hfs] at H
      rw [← hg1]; iexact H
    iunfold dbRestF at Hrest
    icases Hrest with ⟨%i, -, #Hino, Hcl, -, -, %X, Hsw⟩
    -- (gap 6) the backend stopped (the crash invariant's stopped case, under the crash token), and `dfInv`'s closer
    -- half: the whole closer
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    ihave #Hinv2 := Hinv
    iunfold cmtInvKcH at Hinv2
    icases Hinv2 with ⟨-, -, -, -, -, -, #HlastInv⟩
    iunfold cmtInvLastR at HlastInv
    icases HlastInv with ⟨%Last, %htLast, -, #Hinv3⟩
    iinv Hinv3 with Hb Hclose
    imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
    iunfold cmtBodyLast at Hb
    icases Hb with (⟨%Dc, %Dl, %i', -, -, -, -, -, -, >Hct, -⟩ | Hsw | ⟨>#Hstp, Hb⟩)
    · iexfalso
      iapply recTok_recTokF γ
      iframe Htok Hct
    · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hgc] with Hf
      iexfalso; iexact Hf
    imod Hclose $$ [Hb] with -
    · inext
      ileft
      iunfold cmtBodyLast
      iright; iright
      iframe Hstp Hb
    imod df_close γ γL _ gd X $$ [$Hdfi $Hstp $Hgc $Hsw] with ⟨Hgc, Hclo⟩
    isimp only [onFs_some hfs] at Hclo
    ihave Hcl := (bbolt.boltCloser_halves gd.names).2 $$ [$Hcl $Hclo]
    imodintro
    iframe Hnc
    -- the update, through the commit invariant: the stopped backend's record (the current generation's: its share of
    -- `genCur` agrees with the batch lock's, and its file is the database's inode), the token back
    ihave Hau : iprop(notCrashed -∗ AU <{ ∃∃ (Dl Dn : Data), ▷ bbolt.boltCrashRec gd.names i Dl Dn }> @ ⊤ \ ↑gd.names.ns, ∅
        <{ ⌜Dn = C⌝ ∗ bbolt.fileHoldsMDurC i C, COMM notCrashed ∗ recClosedAt γ C }>) $$ [Htok Hgc]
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
      icases Hb with (⟨%Dc, %Dl, %i', -, -, -, -, -, -, >Hct, -⟩ | Hsw | ⟨#Hst, Hds, Hb⟩)
      · iexfalso
        iapply recTok_recTokF γ
        iframe Htok Hct
      · imod cmtSwapL_gen _ _ _ _ _ _ _ _ $$ [$Hsw $Hgc] with Hf
        iexfalso; iexact Hf
      icases Hb with (⟨%Dl, %Dn, %i', Hq, Hrec, HK, >Htk2⟩ | ⟨%Dc, >#Hra, -⟩)
      rotate_left
      · iexfalso
        iapply recTok_recClosed γ
        iframe Htok
        iapply recClosed_of_at γ Dc $$ Hra
      iunfold dbCrashKeep at Hrec
      icases Hrec with ⟨%gd', >Hc', >%hns', Hrec, Hi0⟩
      isimp only [onFs_some hfs] at Hrec
      isimp only [onFs_some hfs] at Hi0
      icases Hi0 with >#Hi0
      icases genCur_agree' γ.db _ _ _ _ $$ [$Hgc $Hc'] with ⟨Hgc, Hc', %Hag⟩
      have hge : gd' = gd := (Option.some.inj Hag).symm
      rw [hge] at hns'
      rw [hge]
      ihave %hi := bbolt.boltIno_agree gd.names i i' $$ [Hino Hi0]
      · iframe Hino Hi0
      subst i'
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hcl
      isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
      iexists Dl, Dn
      iframe Hrec
      isplit
      · -- abort: the record back
        iintro Hrec
        imod Hcl with -
        imod Hclose $$ [Hq Hrec HK Htk2 Hc' Hds] with -
        · inext
          ileft
          iunfold cmtBodyLast
          iright; iright
          iframe Hst Hds
          ileft
          iexists Dl, Dn, i
          iframe Hq HK Htk2
          iunfold dbCrashKeep
          iexists gd
          iframe Hc'
          isplitr
          · ipureintro; exact hns'
          isimp only [onFs_some hfs]
          iframe Hrec Hi0
        imodintro
        iframe Hnc Htok Hgc
      · -- commit: the record taken; the token's halves joined, flipped and discarded (T1: `recClosed`), the
        -- payload and the durable file in its place
        iintro ⟨%hD, Hf⟩
        subst hD
        imod Hcl with -
        imod recTok_closeAt γ Dn $$ [$Htok $Htk2] with #Hrc
        imod Hclose $$ [Hq HK Hf Hds] with -
        · inext
          ileft
          iunfold cmtBodyLast
          iright; iright
          iframe Hst Hds
          iright
          iexists Dn
          iframe Hrc
          ileft
          iexists Dl, i
          iframe Hq
          isimp only [dbFileDurC, onFs_some hfs]
          iframe Hf HK
        imodintro
        iframe Hnc Hrc
    have h' := h (bbolt.CloseHold.inv true iprop(recClosedAt γ C)) db gd.names i C
    simp only [bbolt.closeTok, bbolt.closeHold, bbolt.closeGot, bbolt.closeErr, bbolt.ncAU] at h'
    wp_apply h' $$ [$Hdb $Hino $Hst $Hcl $Hau] as %err ⟨-, Hres⟩
    icases Hres with (⟨%He, Hrc⟩ | %Hbad)
    rotate_left
    · exact absurd hne Hbad
    iapply HΦ
    isplitr
    · ipureintro; exact He
    iexact Hrc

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
  wp_auto
  wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmug2] as ⟨Hwl, Hdbp⟩
  -- (#92 landing 1) `b.mu`'s guard names the stopped batch lock's database: their generations agree
  iunfold bmGuard at Hdbp
  icases Hdbp with ⟨%dbx, Hdbp, Hgq⟩
  iunfold ownDB at Hown
  icases Hown with ⟨%nm, Hown⟩
  icases genCurAt_ownDBN γ.db _ dbx db' nm C $$ [$Hgq $Hown] with ⟨Hgq, Hown, %hdb⟩
  have hdb' : db' = dbx := hdb.symm
  cases hdb'
  -- (gap 6) `dfInv`, which keeps the closer's other half
  icases isBackendG_dfInv G γ P W Pk b Pr $$ Hb with ⟨%γL, #Hdfi⟩
  cases tg with
  | none =>
    iunfold stopOutM at Hhalf
    -- (gap 6) the backend stopped: the commit invariant's stopped case
    icases isBackendG_cmtInvE G γ P W Pk b Pr $$ Hb with ⟨⟨%Pkh', %Hk', %md, #Hcmt, #Htag⟩, -⟩
    ihave %Htg := bModeTag_agree γ md.tagOf none $$ [Htag Htg0]
    · iframe Htag Htg0
    cases md with
    | crash i0' KB IC Out gic gout γt gq hh hKBt => simp [BMode.tagOf] at Htg
    | plain =>
    icases cmtInvMH_plain γ P W Pk Pkh' Pr Hk' $$ Hcmt with ⟨#Hcmt, -⟩
    imod cmtInv_stopped γ P W Pk C _ _ $$ [$Hcmt $Hhalf $Hgq] with ⟨#Hstp, Hhalf, Hgq⟩
    wp_auto
    wp_apply (hClose db' γ γL nm C) $$ [$Hown $Hhalf $Hdfi $Hstp] as %err ⟨%He, Hf⟩
    ihave Hdbp : bmGuard γ.db b 1 $$ [Hdbp Hgq]
    · unfold bmGuard; iexists db'; iframe Hdbp Hgq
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
    | crash i0' KB IC Out gic gout γt gq hh hKBt =>
      simp only [BMode.tagOf, Option.some.injEq] at Htg
      subst Htg
      iunfold cmtInvMH at Hcmt
      wp_auto
      wp_apply (hCloseC db' γ γL P W Pk Pkh' Pr Hk' i0' KB IC Out gic gout γt path2 nm C hns)
        $$ [$Hown $Hcmt $Hhalf $Hlc4 $Hdfi]
        as %err ⟨%He, Hf⟩
      ihave Hdbp : bmGuard γ.db b 1 $$ [Hdbp Hgq]
      · unfold bmGuard; iexists db'; iframe Hdbp Hgq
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
