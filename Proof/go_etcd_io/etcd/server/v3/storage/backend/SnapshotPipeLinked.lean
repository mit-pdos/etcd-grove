/-
The measured pipe for Maintenance.Snapshot. The two permissions returned by
wp_pipe go to different goroutines. The writer may call WriteTo before Size.
The reader deposits its open share after Size, so the writer can close the
snapshot as soon as WriteTo returns, before closing the pipe.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.SnapshotExactLinked
public import Proof.io.PipeExactLinked

@[expose] public section

noncomputable section

namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic
open go_etcd_io.etcd.server.v3.storage.backend
open _root_.Perennial.io (PipeReader PipeWriter)
open io.PipeExact

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The promise on the offered bytes once they reach the reserved length. -/
abbrev image (D : Data) (T : Nat) (bs : List w8) : Prop :=
  boltImage bs D ∧ boltImageLe bs T

/-- The reader's share after it has measured the snapshot. -/
abbrev deposit (sp : Loc) (D : Data) (γ : GName) (T : Nat) : IProp GF :=
  snapOpenLe sp D γ (1 : Qp).half T

/-- Resources given to the goroutine calling WriteTo. -/
def forWriter (sp pw : Loc) (D : Data) (γ : GName) (T size : Nat) (π : Names) : IProp GF :=
  let R := deposit (GF := GF) sp D γ T
  let w : GoInterfaceOk := ⟨go.GoType.PointerType PipeWriter.ty, #pw⟩
  iprop(measuredShare sp D γ (1 : Qp).half T size ∗
    io.writerOkLeIf w size (writer π R) (broken π R) http.errStrOk
      (fun bs => bs.length = size → image D T bs) ∗
    writer π R false [] ∗ □ (ready π R -∗ io.rcCloseOk (GoInterface.ok w)))

/-- Resources kept by the goroutine calling Size and then ReadFull. -/
def forReader (sp pr : Loc) (D : Data) (γ : GName) (T size : Nat) (π : Names) : IProp GF :=
  let R := deposit (GF := GF) sp D γ T
  let r : GoInterfaceOk := ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
  iprop(measuredShare sp D γ (1 : Qp).half T size ∗
    io.readerStream r (reader π R size (image D T)) (fun _ => http.errStrOk) ∗
    (R ={⊤}=∗ reader π R size (image D T) [] ∗ io.rcCloseOk (GoInterface.ok r)))

/-- Connect the measured shares to the concrete ends of the newly allocated pipe. -/
theorem wp_measured (sp : Loc) (D : Data) (γ : GName) (T size : Nat) (hs : 0 < size) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
        measuredShare sp D γ (1 : Qp).half T size ∗ measuredShare sp D γ (1 : Qp).half T size }}
      (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
    {{ (pr pw : Loc), RET (PairV #pr #pw);
      ∃ π, forWriter sp pw D γ T size π ∗ forReader sp pr D γ T size π }} := by
  iintro %Φ ⟨#Hio, Hw, Hr⟩ HΦ
  wp_apply wp_pipe_snapshot (deposit sp D γ T) size (image D T) hs $$ Hio as %pr %pw ⟨%π, He⟩
  iunfold ends at He
  icases He with ⟨#Hwok, Hw0, #Hwc, #Hstream, Hdep⟩
  iapply HΦ
  iexists π
  dsimp only [forWriter, forReader]
  isplitl [Hw Hw0]
  · iframe Hw Hwok Hw0
    iintro !> #Hi
    icases Hwc $$ Hi with ⟨$, -⟩
  iframe Hr Hstream
  iintro Hs
  imod Hdep $$ Hs with ⟨Hr0, #Hrc, -⟩
  imodintro
  iframe Hr0 Hrc

/-- Prepare both goroutines directly from the open snapshot, keeping the
transaction bound and its receipt with the caller. -/
theorem wp_pipe (sp : Loc) (D : Data) (γ : GName) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ snapOpenQ sp D γ 1 }}
      (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
    {{ (pr pw : Loc), RET (PairV #pr #pw);
      ∃ (T size : Nat) (π : Names), ⧖ T ∗ ⌜0 < size ∧ size ≤ bbolt.boltMaxMapSize⌝ ∗
        forWriter sp pw D γ T size π ∗ forReader sp pr D γ T size π }} := by
  iintro %Φ ⟨#Hio, Hs⟩ HΦ
  icases snapOpenQ_measure sp D γ 1 $$ Hs with ⟨%T, %size, #HT, %hs, Hw, Hr⟩
  wp_apply wp_measured sp D γ T size hs.1 $$ [$Hio $Hw $Hr] as %pr %pw ⟨%π, Hw, Hr⟩
  iapply HΦ
  iexists T, size, π
  iframe HT %hs Hw Hr

/-- Read one buffer of at most snapshotSendBufferSize (32 KiB in
server/etcdserver/api/v3rpc/maintenance.go). The bound on the database size secures
the ReadFull arithmetic even when fewer than 32 KiB remain. -/
theorem wp_ReadFull (sp pr : Loc) (D : Data) (γ : GName) (T size : Nat) (π : Names)
    (bs : List w8) (b : GoSlice) (xs : List w8) (eof ueof : GoInterface)
    (hsize : size ≤ bbolt.boltMaxMapSize) (hbuf : xs.length ≤ 32 * 1024) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
        globalAddr _root_.Perennial.io.EOF ↦□ eof ∗
        globalAddr _root_.Perennial.io.ErrUnexpectedEOF ↦□ ueof ∗
        io.readerStream ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
          (reader π (deposit sp D γ T) size (image D T)) (fun _ => http.errStrOk) ∗
        reader π (deposit sp D γ T) size (image D T) bs ∗ b ↦* xs }}
      (App (App (Val (@! _root_.Perennial.io.ReadFull))
        (Val #(interface.mkOk (go.GoType.PointerType PipeReader.ty) #pr))) (Val #b))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      ∃ ys : List w8, ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length ∧
        bs.length + ys.length ≤ size ∧ (size ≤ bs.length + ys.length → image D T (bs ++ ys))⌝ ∗
        io.readFullRes (fun _ => http.errStrOk) eof ueof bs ys xs.length err ∗
        b ↦* (ys ++ xs.drop ys.length) ∗ reader π (deposit sp D γ T) size (image D T) (bs ++ ys) }} :=
  io.PipeExact.wp_readFull pr π (deposit sp D γ T) size (image D T) http.errStrOk
    bs b xs eof ueof (by unfold bbolt.boltMaxMapSize at hsize; omega)

omit [GooseSemantics] [GooseInterp] [GoGlobalContext] in
/-- The handler adds to sent and subtracts it from total without overflow. At loop exit
the bytes form the promised image, even on a short final read. -/
theorem sent_step (D : Data) (T size : Nat) (bs ys : List w8) (total sent n : w64)
    (htotal : sint.Z total = size) (hsent : sint.Z sent = bs.length) (hn : sint.Z n = ys.length)
    (hbound : bs.length + ys.length ≤ size) (himage : size ≤ bs.length + ys.length → image D T (bs ++ ys)) :
    sint.Z (sent + n) = (bs ++ ys).length ∧
      sint.Z (total - (sent + n)) = ((size - (bs ++ ys).length : Nat) : Int) ∧
      (sint.Z (total - (sent + n)) ≤ 0 → image D T (bs ++ ys)) := by
  have hsum : sint.Z (sent + n) = (bs ++ ys).length := by
    rw [List.length_append]; word
  have hleft : sint.Z (total - (sent + n)) = ((size - (bs ++ ys).length : Nat) : Int) := by
    rw [List.length_append] at hsum ⊢
    word
  refine ⟨hsum, hleft, fun h => himage ?_⟩
  rw [List.length_append] at hleft
  omega

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- Measuring the reader's half makes the stream and its deferred Close available. -/
theorem wp_Size (sp pr : Loc) (D : Data) (γ : GName) (T size : Nat) (π : Names) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        forReader sp pr D γ T size π }}
      (App (Val (sp @!! go.GoType.PointerType snapshot.ty @!! go!"Size")) (Val #()))
    {{ (n : w64), RET #n;
      ⌜sint.Z n = size ∧ sint.Z n < 2 ^ 62⌝ ∗
      io.readerStream ⟨go.GoType.PointerType PipeReader.ty, #pr⟩
        (reader π (deposit sp D γ T) size (image D T)) (fun _ => http.errStrOk) ∗
      reader π (deposit sp D γ T) size (image D T) [] ∗
      io.rcCloseOk (interface.mkOk (go.GoType.PointerType PipeReader.ty) #pr) }} := by
  iintro %Φ ⟨#Hbe, Hr⟩ HΦ
  iunfold forReader at Hr
  icases Hr with ⟨Hm, #Hstream, Hdep⟩
  iapply wp_fupd
  wp_apply snapshot.wp_SizeExact sp D γ (1 : Qp).half T size $$ [$Hbe $Hm] as %n ⟨Hs, %hn⟩
  imod Hdep $$ Hs with ⟨Hr0, #Hrc⟩
  imodintro
  iapply HΦ
  iframe %hn Hstream Hr0 Hrc

/-- A failed first write also returns the deposit. Whichever branch WriteTo
takes, the goroutine can call snapshot.Close followed by pw.Close. -/
theorem wp_WriteTo (sp pw : Loc) (D : Data) (γ : GName) (T size : Nat) (π : Names) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        forWriter sp pw D γ T size π }}
      (App (Val (sp @!! go.GoType.PointerType snapshot.ty @!! go!"WriteTo"))
        (Val #(interface.mkOk (go.GoType.PointerType PipeWriter.ty) #pw)))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
      snapOpenQ sp D γ 1 ∗ io.rcCloseOk (interface.mkOk (go.GoType.PointerType PipeWriter.ty) #pw) ∗
      http.errStrOk err }} := by
  iintro %Φ ⟨#Hbe, Hw⟩ HΦ
  iunfold forWriter at Hw
  icases Hw with ⟨Hm, #Hwok, Hw0, #Hwc⟩
  let R := deposit (GF := GF) sp D γ T
  wp_apply snapshot.wp_WriteToExact sp D γ (1 : Qp).half T size _
      (writer π R) (broken π R) (io.writerPlain_pipeWriter #pw)
      $$ [$Hbe $Hm $Hwok $Hw0] as %n %err ⟨Hs, Hret⟩
  ihave Hpost : iprop(http.errStrOk err ∗ ((∃ bs, writer π R true bs) ∨
      (∃ bs xs, broken π R bs xs))) $$ [Hret]
  · icases Hret with (⟨%bs, Hw, %h⟩ | ⟨-, #He, Hshort⟩)
    · rw [h.1]
      isplitr
      · iapply http.errStrOk_nil
      ileft; iexists bs; iexact Hw
    iframe He
    icases Hshort with (⟨%bs, Hw, -⟩ | ⟨%bs, %xs, Hb, -⟩)
    · ileft; iexists bs; iexact Hw
    iright; iexists bs, xs; iexact Hb
  icases Hpost with ⟨#He, Hret⟩
  icases returned π R $$ Hret with ⟨Hr, #Hi, -, -⟩
  ihave #Hclose := Hwc $$ Hi
  ihave Hw := snapOpenLe_snapOpenQ sp D γ _ T $$ Hs
  ihave Hr := snapOpenLe_snapOpenQ sp D γ _ T $$ Hr
  iapply HΦ
  iframe Hclose He
  iapply (snapOpenQ_half sp D γ 1).2 $$ [$Hw $Hr]

end Perennial.EtcdGrove.backend.SnapshotPipe
