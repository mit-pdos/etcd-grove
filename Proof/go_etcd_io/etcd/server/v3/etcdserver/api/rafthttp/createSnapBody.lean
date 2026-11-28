/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp/createSnapBody.lean` (rafthttp stage
7d). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.createSnapBody
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.messageEncoder__encode
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Message__fields
public import Spec.bytes.Buffer__Write
public import Spec.io.MultiReader
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.newSnapshotDigestReader
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.SnapshotDigestLemmas
public import Proof.io.ReaderStreamsRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions]

/-- A `bytes.Buffer` is a writer that never fails (`bytes.Buffer.Write.spec`), of any permission. -/
theorem buffer_writerAtF (hW : bytes.Buffer.Write.spec (GF := GF) (hG := hG)) (b : Loc)
    (A : List w8 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.bytes ⊢
      writerAtF true ⟨go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty, #b⟩
        (bufferM.ownBuffer b) A := by
  iintro #Hpkg
  unfold writerAtF
  iintro !> %p %dq %chunk %bs %Ψ !> ⟨Hp, Hb, -⟩ HΨ
  ihave %Hlen := ownSlice_len p dq chunk $$ Hp
  wp_apply hW b bs p dq chunk $$ [$Hb $Hp] as ⟨Hb, Hp⟩
  iapply HΨ
  iexists chunk.length
  rw [List.take_length]
  iframe
  isplitr
  · ipureintro; refine ⟨?_, Nat.le_refl _, fun _ => rfl⟩
    have : chunk.length < 2 ^ 63 := by have := Hlen.1; word
    word
  isplitr
  · iapply http.errStrOk_nil
  ipureintro; intro _; rfl

set_option maxHeartbeats 4000000 in
theorem rafthttp.createSnapBody.wp_proof
    (hFields : snap.Message.fields.spec (GF := GF) (hG := hG))
    (hEnc : rafthttp.messageEncoder.encode.spec (GF := GF) (hG := hG))
    (hWrite : bytes.Buffer.Write.spec (GF := GF) (hG := hG))
    (hMulti : io.MultiReader.spec (GF := GF) (hG := hG))
    (hNew : rafthttp.newSnapshotDigestReader.spec (GF := GF) (hG := hG))
    (hRead : rafthttp.snapshotDigestReader.Read.spec (GF := GF) (hG := hG))
    (hSet : http.HeaderSetPtr_spec (GF := GF)) :
    rafthttp.createSnapBody.spec (GF := GF) (hG := hG) := by
  intro lg m ml rc st Φ tm hs Hlg Hms
  wp_start as ⟨#Hmsg, #Hml, #Hmb, Hrs, Htm⟩
  ihave %Htnn := http.hdrOwn_not_nil tm hs $$ Htm
  -- the envelope's message, bounded: the sender's bound (raft-entsize [r3c])
  ihave ⟨#HfM, ⟨%tsz, #HfT, -⟩, %rd, %ri, #HfR, %Hrd, #Hwrap, #Hclose⟩ := hFields m ml rc $$ Hmsg
  wp_auto
  rename_i Φs bp
  irename: (bp ↦ (zero_val _root_.Perennial.bytes.Buffer)) => Hb0
  ihave Hbuf := bufferM.ownBuffer_new bp $$ Hb0
  iStructNamed «$r0»
  ipersist w
  ipersist trailer
  ihave #Hbpk : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  ihave #Hhttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave HEOF := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold _root_.Perennial.errors.newVar at HEOF
  icases HEOF with ⟨%xe, #HEOF, -⟩
  ihave #Hwr := buffer_writerAtF hWrite bp (fun _ => iprop(True)) $$ Hbpk
  wp_apply hEnc False «$r0_ptr» ⟨go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty, #bp⟩ ml st
      (bufferM.ownBuffer bp) (fun _ => iprop(True)) [] true Hms $$ [$Hbuf]
    as %err ⟨#Herr, %Hnf, %h', Hbuf, Hok⟩
  · iframe #
    iintro !> %bs %_
    isplit <;> itrivial
  have Hen : err = GoInterface.nil := Hnf rfl
  subst Hen
  ihave %Hok := Hok $$ %rfl
  obtain ⟨bs, Hwire, Hwe, Hbl, Hh⟩ := Hok
  simp only [List.nil_append] at Hh
  subst Hh
  -- the payload: the merged message's reader, through a digest reader setting the trailer
  ihave Hrs' := Hwrap $$ %Φs Hrs
  ihave ⟨%Src0, HS0, #HSr⟩ := backend.readerStreams_strong rd Φs $$ Hrs'
  ihave Htr : http.trMap tm $$ [Htm]
  · iunfold http.trMap; iright; iexists hs; iexact Htm
  wp_auto
  wp_if_destruct
  · exfalso; exact Htnn rfl
  try wp_auto
  rw [recV_func]
  wp_apply (hNew rd _ Src0 (http.trMap tm) (fun _ => True) Φs
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe) [] trivial)
      $$ [$HS0] as %d Hd
  · iframe #
    isplitr
    · iapply HSr
    iunfold digestFinOk
    iintro !> %r1 %dg %Ψ ⟨HS1, Htr⟩ HΨ
    rw [← recV_func]
    wp_auto
    iunfold http.trMap at Htr
    icases Htr with (%Hn | ⟨%hs1, Hh1⟩)
    · exfalso; exact Htnn Hn
    wp_apply hSet trailer_ptr tm hs1 _ _ $$ [Hh1] as Hh1
    · iframe #; iframe
    try wp_auto
    iapply HΨ
    iframe HS1
    iunfold http.trMap; iright; iexists _; iexact Hh1
  try wp_auto
  wp_apply (wp_slice_literal (V := GoInterface)
    [interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Buffer.ty) #bp,
      interface.mkOk (go.GoType.PointerType rafthttp.snapshotDigestReader.ty) #d])
  isplitr
  · ipureintro; rfl
  iintro %slp ⟨Hsl, -⟩
  ihave #Hdr := digest_streamReaderOk hRead d Src0 (http.trMap tm) (fun _ => True) Φs
    (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe) $$ Hpkg
  wp_apply hMulti _ _ bp (msgFrame bs) _ (fun r => digestOwn d Src0 (http.trMap tm) (fun _ => True) Φs
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe) r)
      (http.trMap tm) Φs _ $$ [$Hsl $Hbuf Hd Htr] as %mr Hmr
  · iframe Hd Htr
    iframe #
    unfold http.ioEOF; iexact HEOF
  (try wp_auto)
  wp_alloc rac as Hrac
  iStructNamed Hrac
  ipersist Reader; ipersist Closer
  wp_auto
  iapply HΦ
  iexists bs, ⟨go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.ioutil.ReaderAndCloser.ty,
    #rac⟩
  isplitr
  · ipureintro; exact ⟨rfl, Hwire, Hwe.enc, Hbl⟩
  isplitl [Hmr]
  · unfold snapPre snapPhi
    iunfold http.streamHasF at Hmr
    icases Hmr with ⟨%Src, %e, #He, #Hsr, HSrc, HF, %Hpc⟩
    unfold http.streamHasTr
    iunfold http.streamHasF
    iexists Src, e
    iframe #; iframe HSrc HF
    isplitl
    · iunfold http.streamReaderOk at Hsr
      icases Hsr with ⟨%mri, %Hmri, #HR⟩
      subst Hmri
      iunfold http.streamReaderOk
      iexists _
      isplitr
      · ipureintro; rfl
      iintro !> %r %p %xs %Ψ !> Hpre HΨ
      rw [go_etcd_io.etcd.pkg.v3.ioutil.ReaderAndCloser.TypeAssumptions.ptr_Read_unfold.method_unfold]
      wp_auto
      wp_apply HR $$ [$Hpre]
      iexact HΨ
    ipureintro; exact Hpc
  iunfold rdCloseOk
  iintro !> %Ψ !> - HΨ
  subst Hrd
  rw [go_etcd_io.etcd.pkg.v3.ioutil.ReaderAndCloser.TypeAssumptions.ptr_Close_unfold.method_unfold]
  wp_auto
  wp_apply Hclose
  iexact HΨ

end proof

end EtcdGrove
end Perennial
