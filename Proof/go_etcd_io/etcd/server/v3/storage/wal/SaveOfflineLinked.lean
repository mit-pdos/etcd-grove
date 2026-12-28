/- One-segment WAL save for restore, over the owned file and encoder. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Link
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.StreamBound
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Laws

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Fs WalEnc WalFs

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

def WalFs.entryFrame (Mr : WalMarshal) (c : w32) (e : EntryM) : List w8 :=
  frame (walRecEnc ⟨entryType, hash.crc32.crc32c c (Mr.encEntry e), Mr.encEntry e⟩)



theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.saveEntry.wp_proofOffline
    (P : WalPbIn GF) (Mr : WalMarshal)
    (hm : WalPbIn.MarshalEntLaw P Mr)
    (hg : WalPbIn.GetIndexLaw P) (w en f ep : Loc) (em : EntryM) (enti : w64)
    (W : List w8 → IProp GF)
    (lim : Nat) (out pend : List w8) (c : w32) (hNI : FsNoErrIno)
    (hlen : (Mr.encEntry em).length < 2 ^ 40)
    (hfit : (out ++ pend ++ entryFrame Mr c em).length ≤ lim) :
    ⊢ io.writerStreamPNE (wal.fileWi f) (fun ys => ys.length ≤ lim) W (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) -∗
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗ encEnv ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"enti" w ↦ enti ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ en ∗
       ownEncoder en (wal.fileWi f) c pend ∗ W out ∗ P.entIn ep em }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"saveEntry")) (Val #ep))
    {{ RET #GoInterface.nil;
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"enti" w ↦ em.Index' ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ en ∗
       ∃ (out' pend' : List w8), ⌜out' ++ pend' = out ++ pend ++ entryFrame Mr c em⌝ ∗
         ownEncoder en (wal.fileWi f) (hash.crc32.crc32c c (Mr.encEntry em)) pend' ∗ W out' }} := by
  iintro #Hw
  wp_start as ⟨#Henv, Hfield, Hen, He, Hout, #Hobj⟩
  try wp_auto
  wp_apply (hm ep em) $$ [$Hpkg $Hobj] as %d ⟨Hd, -, %Hdn⟩
  imod ownSlice_persist $$ Hd with #Hd
  unfold go_etcd_io.etcd.server.v3.storage.wal.EntryType
  try wp_auto
  ipersist «$v0»
  have hrs : recSize (recOf ⟨entryType, hash.crc32.crc32c c (Mr.encEntry em), Mr.encEntry em⟩) < 2 ^ 47 := by
    have := recSize_tight entryType (hash.crc32.crc32c c (Mr.encEntry em)) (Mr.encEntry em) (by decide) (by omega)
    omega
  wp_apply (walfs.go_etcd_io.etcd.server.v3.storage.wal.encoder.wp_encodeGNE en (wal.fileWi f)
    W (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) (fun ys => ys.length ≤ lim) out pend c «$r0_ptr» entryType (Mr.encEntry em)
    hrs (fun _ _ hp hy => Nat.le_trans hp.length_le hy) hfit)
    $$ [Hw] [He Hout «$r0»] as %err ⟨%pend', He, -, Hr⟩
  · iexact Hw
  · iframe Henv He Hout
    iunfold encRecIn
    iexists _
    iframe «$r0»
    have hd : (recOf ⟨entryType, 0#32, Mr.encEntry em⟩).data = some (Mr.encEntry em) := by
      simp [recOf, entryType, crcType]
    simp only [hd, recBytes]
    rw [show entryType = W64 2 from rfl]
    iframe «$v0» Hd
    ipureintro; exact Hdn
  icases Hr with (⟨%ys, ⟨%herr, %heq⟩, Hout⟩ | ⟨%a, %b, -, -, Hbad⟩)
  rotate_left
  · ihave %hbad := Hbad
    exact absurd hNI hbad
  subst err
  try wp_auto
  wp_apply (hg ep em) $$ Hobj
  try wp_auto
  iapply HΦ
  iframe Hfield Hen
  iexists (out ++ ys), pend'
  iframe He Hout
  ipureintro
  rw [List.append_assoc, heq, List.append_assoc]
  rfl

theorem go_etcd_io.etcd.server.v3.storage.wal.WAL.encodeState.wp_proofOffline
    (P : WalPbIn GF) (Mr : WalMarshal)
    (hm : WalPbIn.MarshalHsLaw P Mr)
    (w en f sp hp : Loc) (hs : HardStateM) (hne : ¬ hsEmptyP hs)
    (W : List w8 → IProp GF)
    (lim : Nat) (out pend : List w8) (c : w32) (hNI : FsNoErrIno)
    (hlen : (Mr.encState hs).length < 2 ^ 40)
    (hfit : (out ++ pend ++ stateFrame Mr c hs).length ≤ lim) :
    ⊢ io.writerStreamPNE (wal.fileWi f) (fun ys => ys.length ≤ lim) W (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) -∗
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil ∗ encEnv ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"state" w ↦ sp ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ en ∗
       ownEncoder en (wal.fileWi f) c pend ∗ W out ∗ P.hsIn hp hs }}
      (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!!
        go!"encodeState")) (Val #hp))
    {{ RET #GoInterface.nil;
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"state" w ↦ hp ∗
       structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ en ∗
       ∃ (out' pend' : List w8), ⌜out' ++ pend' = out ++ pend ++ stateFrame Mr c hs⌝ ∗
         ownEncoder en (wal.fileWi f) (hash.crc32.crc32c c (Mr.encState hs)) pend' ∗ W out' }} := by
  iintro #Hw
  wp_start as ⟨#Henv, Hfield, Hen, He, Hout, #Hobj⟩
  try wp_auto
  wp_apply (hm hp hs hne) $$ [$Hpkg $Hobj] as %d ⟨Hd, %Hdn⟩
  imod ownSlice_persist $$ Hd with #Hd
  unfold go_etcd_io.etcd.server.v3.storage.wal.StateType
  try wp_auto
  ipersist «$v0»
  have hrs : recSize (recOf ⟨stateType, hash.crc32.crc32c c (Mr.encState hs), Mr.encState hs⟩) < 2 ^ 47 := by
    have := recSize_tight stateType (hash.crc32.crc32c c (Mr.encState hs)) (Mr.encState hs) (by decide) (by omega)
    omega
  wp_apply (walfs.go_etcd_io.etcd.server.v3.storage.wal.encoder.wp_encodeGNE en (wal.fileWi f)
    W (fun _ _ => iprop(⌜¬ FsNoErrIno⌝)) (fun ys => ys.length ≤ lim) out pend c «$r0_ptr» stateType (Mr.encState hs)
    hrs (fun _ _ hp hy => Nat.le_trans hp.length_le hy) hfit)
    $$ [Hw] [He Hout «$r0»] as %err ⟨%pend', He, -, Hr⟩
  · iexact Hw
  · iframe Henv He Hout
    iunfold encRecIn
    iexists _
    iframe «$r0»
    have hd : (recOf ⟨stateType, 0#32, Mr.encState hs⟩).data = some (Mr.encState hs) := by
      simp [recOf, stateType, crcType]
    simp only [hd, recBytes]
    rw [show stateType = W64 3 from rfl]
    iframe «$v0» Hd
    ipureintro; exact Hdn
  icases Hr with (⟨%ys, ⟨%herr, %heq⟩, Hout⟩ | ⟨%a, %b, -, -, Hbad⟩)
  rotate_left
  · ihave %hbad := Hbad
    exact absurd hNI hbad
  subst err
  try wp_auto
  iapply HΦ
  iframe Hfield Hen
  iexists (out ++ ys), pend'
  iframe He Hout
  ipureintro
  rw [List.append_assoc, heq, List.append_assoc]
  rfl

end Perennial.EtcdGrove
