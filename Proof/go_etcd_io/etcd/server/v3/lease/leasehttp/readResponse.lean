/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/readResponse.lean` (ttlhttp T3, 2026-12-05):
`io.ReadAll(io.LimitReader(resp.Body, max+1))` over the body's reader contract (`respRead_spec`, as an
`io.readerOk`: `leasehttp.bodyReaderOk`), the limited reader's (`io.limReaderOk`: its bound is what
`io.ReadAll` asks), then the body closed. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.readResponse
public import Spec.go_etcd_io.etcd.pkg.v3.httputil.GracefulClose
public import Perennial.Spec.io.ReadAll
public import Spec.fmt.ErrorfPlain
public import Proof.io.LimitedReader

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

/-- What an error of a response body's `Read` means (`respRead_spec`'s post): its `Error()` returns,
it was returned by a `Read` of `rd`, and at `io.EOF` (`eof`), for a method but `HEAD`/`CONNECT`, the
handler wrote what was read whole. -/
def leasehttp.bodyE (H : http.HttpNet GF) (rd : GoInterface) (R : http.HReq) (γk : GName) (st : w64)
    (eof : GoInterface) (r : List w8) (err : GoInterface) : IProp GF :=
  iprop(http.errStrOk err ∗ http.readErrOf rd err ∗
    □ (⌜err = eof ∧ R.meth ≠ go!"HEAD" ∧ R.meth ≠ go!"CONNECT"⌝ → □ (H.proto R.host).resp R γk st r))

/-- **A response body is an `io.Reader`** keeping `respReader` as its state and `bodyE` as its errors'
meaning (`respRead_spec`). -/
theorem leasehttp.bodyReaderOk (H : http.HttpNet GF) (hRead : http.respRead_spec H)
    (ri : GoInterfaceOk) (R : http.HReq) (γk : GName) (st : w64) (eof : GoInterface) :
    globalAddr _root_.Perennial.io.EOF ↦□ eof ⊢
    _root_.Perennial.io.readerOk ri (fun _ _ => True)
      (fun r => http.respReader H (GoInterface.ok ri) R γk st r)
      (leasehttp.bodyE H (GoInterface.ok ri) R γk st eof) := by
  iintro #Heof
  unfold _root_.Perennial.io.readerOk
  imodintro
  iintro %r %p %xs %Φ
  imodintro
  iintro ⟨-, HS, Hp⟩ HΦ
  wp_apply (hRead (GoInterface.ok ri) ri R γk st r p xs eof rfl) $$ [HS Hp]
    as %n %err ⟨%ys, %Hn, -, Hp, HS, #Herr, #Hre, %Hty, Himp⟩
  · iframe HS Hp; iexact Heof
  iapply HΦ
  iexists ys
  iframe Hp HS
  isplitr
  · ipureintro; exact Hn
  isplitl
  · unfold _root_.Perennial.io.errAt
    iright
    by_cases hφ : err = eof ∧ R.meth ≠ go!"HEAD" ∧ R.meth ≠ go!"CONNECT"
    · ihave #Hw := Himp $$ %hφ
      imodintro
      unfold leasehttp.bodyE
      iframe Herr Hre
      imodintro
      iintro -
      iexact Hw
    · imodintro
      unfold leasehttp.bodyE
      iframe Herr Hre
      imodintro
      iintro %h
      iexfalso; ipureintro; exact hφ h
  · ipureintro; exact Hty

theorem leasehttp.readResponse.wp_proof
    (hRead : ∀ H : http.HttpNet GF, http.respRead_spec H)
    (hAny : ∀ H : http.HttpNet GF, http.respReadAny_of_spec H)
    (hClose : ∀ H : http.HttpNet GF, http.RespClose_spec H)
    (hGC : httputil.GracefulClose.spec (GF := GF) (hG := hG))
    (hReadAll : _root_.Perennial.io.ReadAll.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.ErrorfPlain.spec (GF := GF) (hG := hG)) :
    leasehttp.readResponse.spec (GF := GF) (hG := hG) := by
  intro H resp st rd Hd R γk hhead hconn
  wp_start as ⟨#Hat, Hrr, #Hrc⟩
  ihave #Hat0 := Hat
  iunfold http.respAt at Hat
  icases Hat with ⟨#Hst, -, #Hbody, %Hrdnn⟩
  cases rd with
  | nil => exact absurd rfl Hrdnn
  | ok ri =>
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave #Heof0 := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold errors.newVar at Heof0
  icases Heof0 with ⟨%xe, #Heof, -⟩
  have heofTy : _root_.Perennial.io.ptrTyped
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe) := by
    intro ii T h _; cases h; exact ⟨xe, rfl⟩
  try wp_auto
  wp_apply io.LimitReader.wp_proof (GoInterface.ok ri) (W64 104857601) as %l Hl
  ihave #Hbr := leasehttp.bodyReaderOk H (hRead H) ri R γk st
    (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe) $$ Heof
  ihave #Hlr := io.limReaderOk l ri (W64 104857601)
    (fun r => http.respReader H (GoInterface.ok ri) R γk st r)
    (leasehttp.bodyE H (GoInterface.ok ri) R γk st
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe)) []
    (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe)
    (by decide) heofTy $$ [Hbr Heof]
  · iframe Hbr; iexact Heof
  have hN : (W64 104857601).toNat = 104857601 := rfl
  wp_apply (hReadAll ⟨go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty, #l⟩
      (io.limS l ri (W64 104857601) (fun r => http.respReader H (GoInterface.ok ri) R γk st r) [])
      (io.limE (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe)
        (W64 104857601) (leasehttp.bodyE H (GoInterface.ok ri) R γk st
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe)) [])
      [] (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe)
      (fun r => by
        unfold io.limS
        iintro ⟨-, -, %h⟩
        ipureintro; rw [hN] at h; omega))
    $$ [Hl Hrr] as %sl %err ⟨%ys, Hsl, HS, Hres⟩
  · iframe Hlr Heof
    unfold io.limS
    rw [show (W64 104857601 - W64 ((([] : List w8).length : Nat) : Int)) = W64 104857601 by decide]
    simp only [List.nil_append]
    iframe
    ipureintro; simp
  unfold io.limS
  icases HS with ⟨Hl, Hrr, %Hys⟩
  simp only [List.nil_append] at Hys ⊢
  rw [hN] at Hys
  ihave %Hlen := ownSlice_len $$ Hsl
  try wp_auto
  icases Hres with (⟨%Herr, #HE⟩ | ⟨%Herr, #HE⟩)
  · -- `io.ReadAll` returned `nil`
    subst Herr
    try wp_auto
    wp_if_destruct
    · -- longer than the limit: `resp.Body.Close()`, then the error
      wp_apply (hClose H (GoInterface.ok ri) ri R γk st ys rfl) $$ [$Hrr] as %cerr -
      ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
      · iPkgInit
      wp_apply wp_slice_literal (V := GoInterface)
      isplitr
      · ipureintro; rfl
      iintro %asl ⟨Hasl, -⟩
      wp_apply hErrorf _ _ _ _ (by refine ⟨_, rfl, ?_⟩; decide) $$ [Hasl]
        as %x ⟨-, %msg, #Hc, %Hpfx, #HM⟩
      · iframe
        fmt_args_intro; simp only [fmt.argOkAt]
        isplitr
        · ileft; ipureintro
          apply fmt.argWf_of_argsWf
          exact .cons_int _ _ _ (.int _) .nil
        itrivial
      try wp_auto
      iapply HΦ
      iright; iright
      iexists x, msg
      iframe Hc HM
      ipureintro; exact ⟨rfl, Hpfx⟩
    · -- within the limit: the body closed, the bytes the whole response
      imod hAny H (GoInterface.ok ri) R γk st ys $$ Hrr with ⟨-, #Hrd⟩
      wp_apply hGC resp st (GoInterface.ok ri) Hd $$ [$Hat0 $Hrc $Hrd]
      try wp_auto
      iapply HΦ
      ileft
      isplitr
      · ipureintro; rfl
      iexists ys
      iframe Hsl
      have hys : ys.length ≤ leasehttp.maxRespSize := by
        have h100 : (W64 104857600).toInt = 104857600 := rfl
        have := Hlen.1; simp only [sint.nat, sint.Z] at Hif this; unfold leasehttp.maxRespSize; omega
      isplitr
      · ipureintro; exact hys
      unfold io.limE
      simp only [List.nil_append]
      icases HE with (%h | #h)
      · exfalso; unfold leasehttp.maxRespSize at hys; rw [hN] at h; omega
      · unfold leasehttp.bodyE
        icases h with ⟨-, -, #Himp⟩
        iapply Himp
        ipureintro; exact ⟨rfl, hhead, hconn⟩
  · -- `io.ReadAll` failed: the body closed, its error returned
    obtain ⟨hnil, hne⟩ := Herr
    cases err with
    | nil => exact absurd rfl hnil
    | ok ei =>
    try wp_auto
    · imod hAny H (GoInterface.ok ri) R γk st ys $$ Hrr with ⟨-, #Hrd⟩
      wp_apply hGC resp st (GoInterface.ok ri) Hd $$ [$Hat0 $Hrc $Hrd]
      try wp_auto
      iapply HΦ
      iright; ileft
      isplitr
      · ipureintro; exact hnil
      unfold io.limE
      icases HE with (%h | #h)
      · exfalso; exact hne h.1
      · unfold leasehttp.bodyE
        icases h with ⟨#He, #Hre, -⟩
        iframe He Hre

end proof

end EtcdGrove
end Perennial
