/- Snapshot runs allocate the client pipe before the first response.
The response content ties each received Blob to the prefix already saved.
Only a completed trailer supplies the restore promise. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotCodecLinked
public import Proof.go_etcd_io.etcd.client.v3.SnapshotReceiveLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend.SnapshotPipe

open Iris Iris.BI Iris.ProofMode EtcdPb
variable [GooseExts]

/-- A data frame with zero bytes remaining ends at a page boundary.
Only the separate trailer can also satisfy the restore checksum test. -/
def Progress (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) (c : SnapshotRespC) : Prop :=
  let file := payload xs ++ c.blob
  file.length < 2 ^ 63 ∧
    (c.remainingBytes = W64 0 → file.length % 512 = 32 →
      ∃ D T, accept D T ∧ RestoreInput D T digest file)

theorem Sent.progress {D : Data} {T size : Nat} {ver : List w8} {total sent : w64}
    {xs : List SnapshotRespC} {c : SnapshotRespC} (s : Sent D T size ver total sent (xs ++ [c]))
    (hl : sint.Z c.remainingBytes = ((size - (payload (xs ++ [c])).length : Nat) : Int))
    (accept : Data → Nat → Prop) (digest : List w8 → List w8) :
    Progress accept digest xs c := by
  have hb := s.bound
  have ht := s.measured
  have ha := s.align
  have he : payload (xs ++ [c]) = payload xs ++ c.blob := by simp [payload]
  rw [he] at hl hb
  constructor
  · word
  intro hz hm
  rw [hz] at hl
  change (0 : Int) = _ at hl
  omega

theorem trailer_progress {D : Data} {T : Nat} {xs : List SnapshotRespC} {c : SnapshotRespC}
    {accept : Data → Nat → Prop} {digest : List w8 → List w8}
    (ha : accept D T) (hi : RestoreInput D T digest (payload (xs ++ [c]))) :
    Progress accept digest xs c := by
  rw [show payload (xs ++ [c]) = payload xs ++ c.blob by simp [payload]] at hi
  exact ⟨hi.fits, fun _ _ => ⟨D, T, ha, hi⟩⟩

variable [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The gRPC down queue already records the order. Use its persistent lower
bound so the client need not trust a separate list of decoded messages. -/
def delivery (γ : StreamNames) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (i : Nat) (c : SnapshotRespC) : IProp GF :=
  iprop(∃ xs : List SnapshotRespC, downLb (Rep := pbSnapshotResponseS) γ xs ∗
      ⌜xs.length = i ∧ Progress accept digest xs c⌝)

variable [_root_.Perennial.context.Assumptions]

theorem delivery_send (γ : StreamNames) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) (c : SnapshotRespC) (h : Progress accept digest xs c) :
    srvSendTok (GF := GF) (Rep := pbSnapshotResponseS) γ xs ⊢
      srvSendTok (Rep := pbSnapshotResponseS) γ xs ∗ delivery γ accept digest xs.length c := by
  iintro H
  ihave ⟨H, #Hlb⟩ := srvSendTok_lb (Rep := pbSnapshotResponseS) γ xs $$ H
  iframe H
  unfold delivery
  iexists xs
  iframe Hlb
  ipureintro; exact ⟨rfl, h⟩

theorem delivery_recv (γ : StreamNames) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) (c : SnapshotRespC) :
    cliRecvTok (GF := GF) (Rep := pbSnapshotResponseS) γ (xs ++ [c]) ∗
      delivery γ accept digest xs.length c ⊢
      cliRecvTok (Rep := pbSnapshotResponseS) γ (xs ++ [c]) ∗ ⌜Progress accept digest xs c⌝ := by
  unfold delivery
  iintro ⟨H, %ys, Hlb, %hp⟩
  ihave ⟨H, #Hx⟩ := cliRecvTok_lb (Rep := pbSnapshotResponseS) γ (xs ++ [c]) $$ H
  ihave %h := downLb_comparable (Rep := pbSnapshotResponseS) γ ys (xs ++ [c]) $$ Hlb Hx
  iframe H
  ipureintro
  obtain ⟨hl, hh⟩ := hp
  rcases h with h|h
  · have he := (List.prefix_of_prefix_length_le h (List.prefix_append xs [c])
      (Nat.le_of_eq hl)).eq_of_length hl
    exact he ▸ hh
  have hu := h.length_le
  rw [List.length_append, List.length_singleton] at hu
  omega

def snapshotSpec (accept : Data → Nat → Prop) (digest : List w8 → List w8) :
    StreamSpec (pbSnapshotResponseS (GF := GF)) :=
  fun γ Dn => iprop(⌜Dn = delivery γ accept digest⌝)

omit [_root_.Perennial.context.Assumptions] in
theorem snapshotSpec_ok (accept : Data → Nat → Prop) (digest : List w8 → List w8) :
    ⊢ streamSpecOk (GF := GF) (Rep := pbSnapshotResponseS) (snapshotSpec accept digest) := by
  unfold streamSpecOk snapshotSpec
  iintro !> %γ
  iexists delivery γ accept digest
  imodintro
  ipureintro; rfl

/-- Use the client receive token and the per-message fact to save the next
response. Neither a complete stream nor the eventual snapshot size is a
precondition. A failure still carries only a prefix of the bytes offered. -/
theorem wp_save_delivery [go_etcd_io.etcd.client.v3.Assumptions]
    (γ : StreamNames) (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) (c : SnapshotRespC) (m resp pw : Loc)
    (π : io.PipeExact.Names) (T : IProp GF) (E : GoInterface → IProp GF) (started : Bool) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      cliRecvTok (Rep := pbSnapshotResponseS) γ (xs ++ [c]) ∗
      delivery γ accept digest xs.length c ∗ snapshotRespRecv resp c ∗
      maintenance.save.pipe pw π T (2 ^ 63) (fun _ => True) E ∗
      io.PipeExact.writer π T started (payload xs) }}
    (App (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"save")) (Val #resp)) (Val #pw))
  {{ (err : GoInterface), RET #err;
      cliRecvTok (Rep := pbSnapshotResponseS) γ (xs ++ [c]) ∗ snapshotRespRecv resp c ∗
      ⌜Progress accept digest xs c⌝ ∗ maintenance.save.result π T E (payload xs) c.blob err }} := by
  iintro %Φ ⟨#Hpkg, Htok, Hd, Hr, Hp, Hw⟩ HΦ
  ihave ⟨Htok, %h⟩ := delivery_recv γ accept digest xs c $$ [Htok Hd]
  · iframe Htok Hd
  iunfold snapshotRespRecv at Hr
  icases Hr with ⟨Hr, %hf⟩
  iapply (maintenance.save.wp_proof m resp pw π T (2 ^ 63) (fun _ => True) E c
    (payload xs) started ⟨Nat.le_of_lt h.1, fun _ => trivial⟩) $$ [Hr Hp Hw]
  · iframe Hpkg Hr Hp Hw
  inext
  iintro %err ⟨Hr, Hres⟩
  iapply HΦ
  unfold snapshotRespRecv
  iframe Htok Hr Hres %hf %h

omit [_root_.Perennial.context.Assumptions] in
/-- The checksum test is made on the bytes that reached the pipe reader.
This uses the last response's remaining count too. A partial transfer
followed by an error is not certified by its file length alone. -/
theorem received_restore (accept : Data → Nat → Prop) (digest : List w8 → List w8)
    (xs : List SnapshotRespC) (c : SnapshotRespC) (file : List w8)
    (π : io.PipeExact.Names) (T : IProp GF) (E : GoInterface → IProp GF)
    (h : Progress accept digest xs c) (hz : c.remainingBytes = W64 0)
    (hm : file.length % 512 = 32) :
    maintenance.save.result π T E (payload xs) c.blob GoInterface.nil ∗
      io.PipeExact.reader π T (2 ^ 63) (fun _ => True) file ⊢
    io.PipeExact.writer π T true (payload xs ++ c.blob) ∗
      io.PipeExact.reader π T (2 ^ 63) (fun _ => True) file ∗
      ⌜∃ D txid, accept D txid ∧ RestoreInput D txid digest file⌝ := by
  iintro H
  ihave ⟨Hw, Hr, %he⟩ := maintenance.save.reader_agree π T (2 ^ 63)
    (fun _ => True) E (payload xs) c.blob file $$ H
  iframe Hw Hr
  ipureintro
  subst file
  exact h.2 hz hm
