/- From the typed Snapshot stream to the receiving goroutine's pipe.
In particular a failed transparent retry can produce a bare EOF.
Keep the bytes already delivered even when grpc consumes the receive token. -/
module
public import Proof.go_etcd_io.etcd.client.v3.SnapshotDeliveryLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotCloseLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std EtcdPb io.PipeExact
open go_etcd_io.etcd.cache.v3 (statusErrOk)

variable [GooseExts]

/-- The loop only advances after a successful save. -/
inductive Saved (accept : Data → Nat → Prop) (digest : List w8 → List w8) :
    List SnapshotRespC → Prop where
  | nil : Saved accept digest []
  | snoc {xs : List SnapshotRespC} {c : SnapshotRespC} :
      Saved accept digest xs → Progress accept digest xs c → Saved accept digest (xs ++ [c])

theorem Saved.restore {accept : Data → Nat → Prop} {digest : List w8 → List w8}
    {xs : List SnapshotRespC} (h : Saved accept digest xs)
    (hz : ∀ c, xs.getLast? = some c → c.remainingBytes = W64 0)
    (hm : (payload xs).length % 512 = 32) :
    ∃ D txid, accept D txid ∧ RestoreInput D txid digest (payload xs) := by
  cases h with
  | nil => simp [payload] at hm
  | @snoc ys c _ hp =>
    rw [show payload (ys ++ [c]) = payload ys ++ c.blob by simp [payload]] at hm ⊢
    exact hp.2 (hz c (by simp)) hm

variable [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- A saved response advances the exact writer offset for the next Recv. -/
theorem save_advance {E : GoInterface → IProp GF} (π : Names) (T : IProp GF) (accept : Data → Nat → Prop)
    (digest : List w8 → List w8) (xs : List SnapshotRespC) (c : SnapshotRespC)
    (hs : Saved accept digest xs) (hp : Progress accept digest xs c) :
    maintenance.save.result π T E (payload xs) c.blob GoInterface.nil ⊢
      writer π T true (payload (xs ++ [c])) ∗ ⌜Saved accept digest (xs ++ [c])⌝ := by
  unfold maintenance.save.result
  iintro (⟨-, Hw⟩ | ⟨%hne, -⟩)
  · rw [show payload (xs ++ [c]) = payload xs ++ c.blob by simp [payload]]
    iframe Hw
    ipureintro; exact .snoc hs hp
  exact absurd rfl hne

/-- Only grpc's genuine EOF arm returns downClosed. On any error we retain the
lower bound obtained before Recv. A failed backoff or replay can also
end a receive, but only before the first response. -/
def recvEnd (γ : StreamNames) (E : GoInterface → IProp GF) (xs : List SnapshotRespC)
    (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∗ statusErrOk err ∗ downLb (Rep := pbSnapshotResponseS) γ xs ∗
    ((eofIs err ∗ downClosed (Rep := pbSnapshotResponseS) γ xs) ∨ cliStreamErr err E ∨
      (⌜xs = []⌝ ∗ cliOpenErr err ∗ □ E err)))

instance recvEnd_persistent (γ : StreamNames) (E : GoInterface → IProp GF)
    (xs : List SnapshotRespC) (err : GoInterface) :
    Persistent (recvEnd γ E xs err) := by unfold recvEnd; infer_instance

variable [go_etcd_io.etcd.client.v3.Assumptions]

/-- The two branches needed at ss.Recv. The success resources are exactly
those of wp_save_delivery. Failure can be passed to logAndCloseWithError. -/
theorem wp_snapshot_recv {Req : StreamMsg GF} (si : GoInterfaceOk) (γ : StreamNames)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (Up : Nat → Req.M → IProp GF) (Md : GoString → GrpcMd → IProp GF)
    (cd : context.ContextDesc (IProp GF)) (Ok : IProp GF → Prop) (E : GoInterface → IProp GF)
    (xs : List SnapshotRespC) (R : IProp GF) (hok : Ok R) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
    cliBidiStreamIs (GoInterface.ok si) γ Req pbSnapshotResponseS Up Md
      (fun _ _ => delivery γ accept digest) cd Ok E ∗ R ∗ cliRecvTok (Rep := pbSnapshotResponseS) γ xs }}
    (App (Val #(methods si.ty go!"Recv" si.v)) (Val #()))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); R ∗
    ((⌜err = GoInterface.nil⌝ ∗ ∃ c : SnapshotRespC,
      cliRecvTok (Rep := pbSnapshotResponseS) γ (xs ++ [c]) ∗
      delivery γ accept digest xs.length c ∗ snapshotRespRecv resp c) ∨
     (⌜resp = null⌝ ∗ recvEnd γ E xs err)) }} := by
  iintro %Φ ⟨#Hio, #Hs, HR, Htok⟩ HΦ
  ihave ⟨Htok, #Hlb⟩ := cliRecvTok_lb (Rep := pbSnapshotResponseS) γ xs $$ Htok
  iunfold cliBidiStreamIs at Hs
  icases Hs with ⟨%si', %he, -, #Hrecv, -⟩
  cases he
  iapply Hrecv $$ %xs %R [HR Htok]
  · iframe HR Htok
    ipureintro; exact hok
  iintro !> %resp %err ⟨HR, Hres⟩
  iapply HΦ
  iframe HR
  icases Hres with (⟨%hn, %a, %md, %c, -, -, Hc, Hd, Htok⟩ |
      ⟨%hn, #Heof, %hne, -, #Hend⟩ | ⟨%hn, #Herr⟩)
  · ileft
    isplitr
    · ipureintro; exact hn
    iexists c
    iframe Htok Hd Hc
  · ihave #Hstatus := eof_statusErrOk err $$ [$Hio $Heof]
    iright; unfold recvEnd
    iframe %hn %hne Hstatus Hlb
    ileft; iframe Heof Hend
  · ihave #He := Herr
    iunfold cliStreamErr at He
    icases He with ⟨%hne, #Hstatus, -⟩
    iright; unfold recvEnd
    iframe %hn Hstatus Hlb
    isplitr
    · ipureintro; exact hne.1
    iright; ileft; iexact Herr

/-- A receipt can be shared after closing. The writer's cursor is locked away
so that it can be compared with the reader's half, even on the empty stream. -/
def sealed (π : Names) (file : List w8) : IProp GF :=
  inv nroot (cursor π file)

instance sealed_persistent (π : Names) (file : List w8) :
    Persistent (sealed (GF := GF) π file) := by unfold sealed; infer_instance

omit [go_etcd_io.etcd.client.v3.Assumptions] [go.Semantics] in
theorem seal_writer (π : Names) (T : IProp GF) (started : Bool) (file : List w8) :
    writer π T started file ⊢ |={⊤}=> sealed π file := by
  unfold writer sealed
  iintro ⟨Hc, -, -⟩
  imod inv_alloc nroot ⊤ (cursor π file) $$ [Hc] with #Hi
  · inext; iexact Hc
  imodintro; iexact Hi

omit [go_etcd_io.etcd.client.v3.Assumptions] [go.Semantics] in
theorem sealed_agree (π : Names) (T : IProp GF) (out file : List w8) :
    ⊢ sealed π out -∗ reader π T (2 ^ 63) (fun _ => True) file ={⊤}=∗
      reader π T (2 ^ 63) (fun _ => True) file ∗ ⌜file = out⌝ := by
  unfold sealed reader cursor
  iintro #Hi ⟨Hr, Hready, %hok⟩
  iinv Hi with >Hw Hclose
  ihave %he := ghostVar_agree _ _ _ _ _ $$ Hr Hw
  imod Hclose $$ [Hw] with -
  · inext; iexact Hw
  imodintro
  iframe Hr Hready
  ipureintro; exact ⟨hok, he⟩

/-- After a receive failure the bytes are precisely the previously saved
responses. The close errors on a failed save instead allow a partial blob. -/
theorem wp_close_recvEnd (γ : StreamNames) (π : Names) (T : IProp GF)
    (E : GoInterface → IProp GF) (xs : List SnapshotRespC) (started : Bool)
    (m pw : Loc) (err : GoInterface) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ maintenanceLogger m ∗
    closeWith ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩ (readErr statusErrOk) ∗
    writer π T started (payload xs) ∗ recvEnd γ E xs err }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"logAndCloseWithError")) (Val #err)) (Val #pw))
  {{ RET #(); recvEnd γ E xs err ∗ sealed π (payload xs) }} := by
  iintro %Φ ⟨#Hpkg, #Hm, #Hclose, Hw, #Hend⟩ HΦ
  ihave #H := Hend
  iunfold recvEnd at H
  icases H with ⟨%hne, #He, -⟩
  cases err with
  | nil => exact absurd rfl hne
  | ok e =>
    imod seal_writer π T started (payload xs) $$ Hw with #Hsealed
    ihave #Hr := maintenance.readErr_status _ $$ He
    iapply (maintenance.logAndCloseWithError.wp_proofPipe m pw e statusErrOk)
      $$ [$Hpkg $Hm $He $Hclose $Hr]
    inext
    iintro -
    iapply HΦ; iframe Hend Hsealed

theorem wp_close_save_error (π : Names) (T : IProp GF) (xs : List SnapshotRespC)
    (c : SnapshotRespC) (m pw : Loc) (err : GoInterface) (hne : err ≠ GoInterface.nil) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ maintenanceLogger m ∗
    closeWith ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩ (readErr statusErrOk) ∗
    maintenance.save.result π T statusErrOk (payload xs) c.blob err }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"logAndCloseWithError")) (Val #err)) (Val #pw))
  {{ RET #(); statusErrOk err ∗ ∃ k : Nat, ⌜k ≤ c.blob.length⌝ ∗
      sealed π (payload xs ++ c.blob.take k) }} := by
  iintro %Φ ⟨#Hpkg, #Hm, #Hclose, Hres⟩ HΦ
  iunfold maintenance.save.result at Hres
  icases Hres with (⟨%hn, -⟩ | ⟨-, -, #He, %k, %hk, Hw⟩)
  · exact absurd hn hne
  cases err with
  | nil => exact absurd rfl hne
  | ok e =>
    imod seal_writer π T true _ $$ Hw with #Hsealed
    ihave #Hr := maintenance.readErr_status _ $$ He
    iapply (maintenance.logAndCloseWithError.wp_proofPipe m pw e statusErrOk)
      $$ [$Hpkg $Hm $He $Hclose $Hr]
    inext
    iintro -
    iapply HΦ
    iframe He
    iexists k
    iframe %hk Hsealed

omit [go_etcd_io.etcd.client.v3.Assumptions] [go.Semantics] in
/-- A checksum-shaped file and final zero remaining count suffice after a
receive failure, regardless of which EOF arm ended the stream. -/
theorem sealed_restore (π : Names) (T : IProp GF) (xs : List SnapshotRespC) (file : List w8)
    (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (hs : Saved accept digest xs) (hz : ∀ c, xs.getLast? = some c → c.remainingBytes = W64 0)
    (hm : file.length % 512 = 32) :
    ⊢ sealed π (payload xs) -∗ reader π T (2 ^ 63) (fun _ => True) file ={⊤}=∗
      reader π T (2 ^ 63) (fun _ => True) file ∗
      ⌜file = payload xs ∧ ∃ D txid, accept D txid ∧ RestoreInput D txid digest file⌝ := by
  iintro #Hseal Hr
  imod sealed_agree π T (payload xs) file $$ Hseal Hr with ⟨Hr, %he⟩
  imodintro; iframe Hr
  ipureintro
  subst file
  exact ⟨rfl, hs.restore hz hm⟩

end Perennial.EtcdGrove.backend.SnapshotPipe
