/- One-segment WAL save for restore, over the owned file and encoder. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.SaveOfflineLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalEnc WalFs

variable [GooseExts]

def WalFs.savedBytes (Mr : WalMarshal) (out : List w8) (c : w32) (em : EntryM) (hs : HardStateM) : List w8 :=
  out ++ entryFrame Mr c em ++ stateFrame Mr (hash.crc32.crc32c c (Mr.encEntry em)) hs

def WalFs.savedCrc (Mr : WalMarshal) (c : w32) (em : EntryM) (hs : HardStateM) : w32 :=
  hash.crc32.crc32c (hash.crc32.crc32c c (Mr.encEntry em)) (Mr.encState hs)

/-- A metadata record, one add-member entry and one hard state fit in the
preallocated segment, with room left for the snapshot. -/
theorem WalFs.savedBytes_room (Mr : WalMarshal) (md : List w8) (c : w32)
    (em : EntryM) (hs : HardStateM) (hMr : WalMarshalCreateOk Mr)
    (hmd : md.length ≤ 2 ^ 10) (hent : (Mr.encEntry em).length ≤ 2 ^ 20 + 41)
    (hhs : (Mr.encState hs).length ≤ 33) :
    (savedBytes Mr (createStream Mr md) c em hs).length ≤ 2 ^ 21 := by
  have h5 := frame_walRecEnc_tight entryType (hash.crc32.crc32c c (Mr.encEntry em))
    (Mr.encEntry em) (by decide) (by omega)
  have h6 := frame_walRecEnc_tight stateType
    (hash.crc32.crc32c (hash.crc32.crc32c c (Mr.encEntry em)) (Mr.encState hs))
    (Mr.encState hs) (by decide) (by omega)
  unfold savedBytes entryFrame stateFrame
  rw [createStream_frames Mr md hMr]
  unfold snapFrame
  have h1 := frame_walRecEnc_tight crcType (hash.crc32.crc32c 0#32 []) [] (by decide) (by simp)
  have h2 := frame_walRecEnc_tight metadataType (hash.crc32.crc32c (hash.crc32.crc32c 0#32 []) md) md
    (by decide) (by omega)
  have h3 := frame_walRecEnc_tight snapshotType (hash.crc32.crc32c (hash.crc32.crc32c
    (hash.crc32.crc32c 0#32 []) md) (Mr.encSnap snapC0.model true)) (Mr.encSnap snapC0.model true) (by decide)
    (by
      have h4 : (Mr.encSnap snapC0.model true).length < 2 ^ 8 := by
        rw [hMr.2, hMr.1]; simp [snapC0, snapEnc, optVarintField, optBytesField, varintEnc]
      omega)
  have h4 : (Mr.encSnap snapC0.model true).length < 2 ^ 8 := by
    rw [hMr.2, hMr.1]; simp [snapC0, snapEnc, optVarintField, optBytesField, varintEnc]
  simp only [List.length_nil, List.length_append] at h1 ⊢
  omega

variable [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]


set_option maxHeartbeats 1000000 in
theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.Save.wp_proofOffline
    (P : WalPbIn GF) (Mr : WalMarshal) (U : WalUnmarshal)
    (hL : WalPbLaws P Mr U) (hm : WalPbIn.MarshalHsLaw P Mr)
    (w lg : Loc) (dir : GoString) (mp : GoSlice) (md : List w8) (en lt f : Loc)
    (hp : Loc) (hs : HardStateM) (sl : GoSlice) (ep : Loc) (em : EntryM)
    (W : List w8 → IProp GF) (S : List w8 → IProp GF)
    (lim : Nat) (out : List w8) (c : w32) (hNI : FsNoErrIno) (hne : ¬ hsEmptyP hs)
    (hseek : walPreSeekOk f W lim) (hsync : walPreSyncOk f W S)
    (hlim : lim < 64000000) (hlen : (Mr.encEntry em).length < 2 ^ 40)
    (hfit : (savedBytes Mr out c em hs).length ≤ lim) :
    ⊢ io.writerStreamPNE (wal.fileWi f) (fun ys => ys.length ≤ lim) W (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) -∗
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
       walPreIn w lg dir mp md en lt f (W64 0) (W64 0) ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"state" w ↦ (null : Loc) ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
       ownEncoder en (wal.fileWi f) c [] ∗ W out ∗ P.hsIn hp hs ∗ sl ↦*□ [ep] ∗ P.entIn ep em }}
      (App (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"Save")) (Val #hp)) (Val #sl))
    {{ RET #GoInterface.nil;
       walPreIn w lg dir mp md en lt f (W64 0) em.Index' ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"state" w ↦ hp ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) ∗
       ownEncoder en (wal.fileWi f) (savedCrc Mr c em hs) [] ∗ S (savedBytes Mr out c em hs) }} := by
  iintro #Hw
  wp_start as ⟨Hpre, Hstate, Hdrop, He, Hout, #Hhs, #Hsl, #Hent⟩
  ihave %hsl := ownSlice_len $$ Hsl
  have hl : sint.Z sl.len = 1 := by
    simp at hsl
    word
  try wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  try wp_auto
  ihave #Hwi : (wal.walInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  ihave #Hmax := wal.walInit_maxSaveBatch $$ Hwi
  ihave #Hseg := wal.walInit_segSize $$ Hwi
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave HL : (∃ (j : w64) (nb : w64) (p : Loc),
      "i" ∷ i_ptr ↦ j ∗ "n" ∷ n_ptr ↦ nb ∗ "e" ∷ e_ptr ↦ p ∗
      "%Hj" ∷ ⌜(j = W64 0 ∧ nb = W64 0) ∨ j = W64 1⌝ : IProp GF) $$ [i n e]
  · iexists W64 0, W64 0, _
    iframe
    ipureintro; exact Or.inl ⟨rfl, rfl⟩
  wp_for HL
  rcases Hj with ⟨rfl, rfl⟩ | rfl
  · have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by word
    rw [decide_eq_true hb.2]
    simp only [↓reduceIte]
    try wp_auto
    try simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [ep] DFrac.discard ep hb.1 $$ [Hsl] as -
    · iframe #; ipureintro; rfl
    try wp_auto
    wp_apply (hL.size ep em) $$ [] as %sz %Hsz
    · iframe #
    try wp_auto
    have hsz : sint.Z sz = (Mr.encEntry em).length := Hsz (by omega)
    wp_if_destruct
    · exfalso; word
    wp_for_post
    iframe
    iexists W64 1, _, _
    iframe
    ipureintro; right; rfl
  rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z sl.len by word)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  try wp_auto
  iunfold walPreIn at Hpre
  icases Hpre with ⟨%locks, Hlg, #Hlgok, Hdir, Hmd, #Hmds, Hns, #Hmu, Henti, Hsnapi, Hfe, %Hen,
    Hlocks, Hls, Hcap, #Hlt⟩
  icases Hmu with ⟨%γHmu, #Hmu⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_apply sync.Mutex.wp_Lock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hsync] as ⟨Hown, -⟩
  try wp_auto
  wp_apply (hL.isEmpty hp hs) $$ [] as %b %hb
  · iexact Hhs
  have hb0 : b = false := by cases b <;> first | rfl | exact absurd (hb.mp rfl) hne
  subst b
  try wp_auto

  by_cases hpn : hp = null
  · subst hp
    ihave %hz := hL.zero.1 hs $$ Hhs
    subst hs
    exact absurd ⟨rfl, rfl, rfl⟩ hne
  rw [decide_eq_false hpn]
  try wp_auto
  imod hL.zero.2 _ ⊤ $$ «$r0» with #Hz
  wp_apply (hL.mustSync hp «$r0_ptr» hs hsZero sl.len) $$ [] as %ms %hms
  · iframe Hhs Hz
  have hmst : ms = true := hms.mpr (Or.inl (by word))
  subst ms
  try wp_auto
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil $$ []
  · iPkgInit
  ihave #Hmet := wal.walInit_metrics $$ Hwi
  ihave #Henv : (encEnv : IProp GF) $$ []
  · iunfold encEnv; iframe #
  rename_i _ i_ptr_1
  ihave HI : (∃ (j k0 : w64),
      "i" ∷ i_ptr ↦ j ∗ "i0" ∷ i_ptr_1 ↦ k0 ∗
      "Hfe" ∷ structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ en ∗
      "Hloop" ∷ ((⌜j = W64 0⌝ ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"enti" w ↦ (W64 0) ∗
        ownEncoder en (wal.fileWi f) c [] ∗ W out) ∨
       (⌜j = W64 1⌝ ∗
        structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"enti" w ↦ em.Index' ∗
        ∃ out' pend', ⌜out' ++ pend' = out ++ entryFrame Mr c em⌝ ∗
          ownEncoder en (wal.fileWi f) (hash.crc32.crc32c c (Mr.encEntry em)) pend' ∗ W out')) : IProp GF)
    $$ [-HΦ «$res0» w ents st Hlg Hdir Hmd Hns Hsnapi Hlocks Hls Hcap Hown Hdefer Hdrop Hstate mustSync]
  · iexists W64 0, _
    iframe
    ileft
    iframe
    ipureintro; rfl
  wp_for HI
  icases Hloop with (⟨%hj, Henti, He, Hout⟩ | ⟨%hj, Henti, %out', %pend', %heq, He, Hout⟩)
  · subst j
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by word
    rw [decide_eq_true hb.2]
    simp only [↓reduceIte]
    try wp_auto
    try simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [ep] DFrac.discard ep hb.1 $$ [Hsl] as -
    · iframe #; ipureintro; rfl
    try wp_auto
    try simp only [hb, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0)) [ep] DFrac.discard ep hb.1 $$ [Hsl] as -
    · iframe #; ipureintro; rfl
    try wp_auto
    have hfit' : (out ++ [] ++ entryFrame Mr c em).length ≤ lim := by
      simp only [savedBytes, List.length_append, List.length_nil] at hfit ⊢; omega
    wp_apply (go_etcd_io.etcd.server.v3.storage.wal.WAL.saveEntry.wp_proofOffline
        P Mr hL.marshalEnt hL.getIndex w en f ep em (W64 0) W lim out [] c hNI hlen hfit')
      $$ [Hw] [Henti Hfe He Hout] as ⟨Henti, Hfe, %out1, %pend1, %heq1, He, Hout⟩
    · iexact Hw
    · iframe; iframe #
    try wp_auto
    wp_for_post
    iframe
    iexists W64 1, _
    iframe
    iright
    iframe Henti
    isplitr
    · ipureintro; rfl
    iexists out1, pend1
    iframe He Hout
    ipureintro; simpa using heq1
  subst j
  rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z sl.len by word)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  try wp_auto

  rw [decide_eq_true (show sint.Z (W64 0) < sint.Z sl.len by word)]
  try wp_auto
  wp_apply (hL.isEmpty hp hs) $$ [] as %b %hb
  · iexact Hhs
  have hb0 : b = false := by cases b <;> first | rfl | exact absurd (hb.mp rfl) hne
  subst b
  try wp_auto
  have hfit2 : (out' ++ pend' ++ stateFrame Mr (hash.crc32.crc32c c (Mr.encEntry em)) hs).length ≤ lim := by
    rw [heq]; exact hfit
  wp_apply (go_etcd_io.etcd.server.v3.storage.wal.WAL.encodeState.wp_proofOffline
      P Mr hm w en f «$r0_ptr» hp hs hne W lim out' pend' _ hNI (by have := hL.encState hs; omega) hfit2)
    $$ [Hw] [Hstate Hfe He Hout] as ⟨Hstate, Hfe, %out2, %pend2, %heq2, He, Hout⟩
  · iexact Hw
  · iframe; iframe #
  rw [heq] at heq2
  have hlen2 : out2.length + pend2.length ≤ lim := by
    rw [← List.length_append, heq2]; exact hfit
  try wp_auto
  wp_apply (walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_tail w locks [] lt (DFrac.own 1) (DFrac.own 1))
    $$ [Hlocks Hls] as ⟨Hlocks, Hls⟩
  · iframe
  ihave #Hlt0 := Hlt
  iunfold fileutil.lockedFile at Hlt0
  iStructNamed Hlt0
  rw [MethodUnfold.method_unfold
    (t := go.GoType.PointerType go_etcd_io.etcd.client.pkg.v3.fileutil.LockedFile.ty) (m := go!"Seek")]
  wp_call
  try wp_auto
  wp_apply (hseek out2 (by omega)) $$ [Hout] as Hout
  · iexact Hout
  try wp_auto
  rw [decide_eq_true (show sint.Z (W64 (out2.length : Int)) < sint.Z (W64 64000000) by word)]
  try wp_auto
  wp_apply (walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_syncPreL
      w lg dir mp md en [] lt f (W64 0) em.Index' W (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) S lim
      out2 pend2 (savedCrc Mr c em hs) hlen2 hsync)
      $$ [Hw] [Hlg Hdir Hmd Hns Henti Hsnapi Hfe Hlocks Hls Hcap He Hout] as %err ⟨Hpre, He, Hr⟩
  · iexact Hw
  · iframe; iframe #
    iunfold walPreInL; iexists locks; simp only [List.nil_append]
    iframe; iframe #; ipureintro; exact Hen
  icases Hr with (⟨%herr, HS⟩ | ⟨-, (%hbad | ⟨%hbad, -⟩)⟩)
  rotate_left
  · exact absurd hNI hbad
  · exact absurd hNI hbad
  subst err
  try wp_auto
  wp_apply sync.Mutex.wp_Unlock _ _ (BI.pure True : IProp GF) $$ [$Hmu $Hsync $Hown]
  try wp_auto
  iapply HΦ
  iunfold walPreInL at Hpre
  simp only [List.nil_append]
  rw [heq2]
  iframe Hstate Hdrop He
  isplitl [Hpre]
  · iunfold walPreIn; iexact Hpre
  unfold savedBytes
  iexact HS

end Perennial.EtcdGrove
