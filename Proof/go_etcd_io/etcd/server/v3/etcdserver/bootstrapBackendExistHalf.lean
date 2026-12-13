/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendExistHalf.lean` (hNS H7, N4 T4 rev. 4 (G3),
2026-12-09): `fileutil.Exist(p)` at code's fraction of a claim holding the name's last component. At the program's
file-extension instances (`backend.theFs`; the claim is `False` without them): no entry, `os.Stat.wp_absentS` (an
error, any fraction); a file, `os.Stat.wp_fileAnySW`, which fails only where `theFs`'s `FsNoErrAll` allows
(`fsNoErrAt_of_all`), so `Exist` answers `true`; `Exist.spec` (the WAL Link's `fileutil.wp_Exist`) gives the answer.
As `bootstrapBackendExistNamed.wp_proof`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendExistHalf
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.Exist
public import Proof.os.StatS
public import Proof.os.StatNE
public import Proof.runtime.RootClaim

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-F. The fractional name check also rules out absence on a positive answer. -/
abbrev bootstrapBackend.existHalfIff.law : Prop :=
  ∀ (p : GoString) (N : Fs.NameSet) (j : Fs.Ino) (q : Qp) (h : Fs.NamesH),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      bootstrapBackend.existHalfPre p N j q h }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #p))
  {{ (x : Bool), RET #x; bootstrapBackend.existHalfPre p N j q h ∗
      ⌜∀ (d b : GoString), p = Fs.child d b → NameOk b → (x = false ↔ h.cur !! b = none)⌝ }}

theorem bootstrapBackendExistHalf.wp_proofIff
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.existHalfIff.law (GF := GF) (hG := hG) := by
  intro p N j q h
  rcases hfs : backend.theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [bootstrapBackend.existHalfPre, backend.onFs_none hfs]
    iintro %Φ ⟨-, H⟩ -
    iexfalso; iexact H
  simp only [bootstrapBackend.existHalfPre, backend.onFs_some hfs]
  iintro %Φ ⟨-, H⟩ HΦ
  icases H with ⟨%R, %d, %b, %dq, %qc, ⟨%hp, %hb, %hN, %hfit, %hnd⟩, #Hinv, #Hsi, Hpath, Hperm, Hn⟩
  subst hp
  have hne : FsNoErrAt (child d b) := fsNoErrAt_of_all hfit
  -- what `Stat` leaves: the pieces, and an answer `nil` only if the name holds something
  have hStat :
      {{ osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R d dq j ∗ osNames j N (DFrac.own q) h ∗
          osCallPerm (callKey R d) qc }}
        (App (Val (@! os.Stat)) (Val #(child d b)))
      {{ (fi : GoInterface) (err : GoInterface), RET (PairV #fi #err); osPathS R d dq j ∗
          osNames j N (DFrac.own q) h ∗ osCallPerm (callKey R d) qc ∗
          ⌜err ≠ interface.nil ↔ h.cur !! b = none⌝ }} := by
    iintro %Ψ Hpre HΨ
    rcases hcur : h.cur !! b with _ | n
    · wp_apply os.Stat.wp_absentS d b R j N dq (DFrac.own q) h qc hb hN hcur $$ Hpre
        as %fi %err ⟨Hp, Hn, Hperm, %he⟩
      iapply HΨ
      iframe
      ipureintro; simp [he]
    · rcases n with i | J
      · wp_apply os.Stat.wp_fileAnySW d b R j i N dq (DFrac.own q) h qc hb hN hcur $$ Hpre
          as %fi %err ⟨Hp, Hn, Hperm, Hor⟩
        iapply HΨ
        iframe
        icases Hor with (⟨%fs, %sz, %he, -⟩ | %he)
        · ipureintro; simp [he.1]
        · ipureintro; exact (he.2 hne).elim
      · exact (hnd J hcur).elim
  wp_apply (@hEx Sx okx hasx (child d b) _ _ hStat) $$ [Hpath Hperm Hn]
    as %x ⟨%err, %hx, Hpath, Hn, Hperm, %herr⟩
  · iframe Hpath Hperm Hn; iframe #
  iapply HΦ
  isplitl [Hpath Hperm Hn]
  · iexists R, d, b, dq, qc
    iframe Hpath Hperm Hn
    iframe #
    ipureintro; exact ⟨rfl, hb, hN, hfit, hnd⟩
  ipureintro
  intro d' b' hp' hb'
  obtain ⟨-, rfl⟩ := child_eq hb hb' hp'
  simpa [hx] using herr

theorem bootstrapBackendExistHalf.wp_proof
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Exist.spec (GF := GF) (hG := hG)) :
    bootstrapBackendExistHalf.spec (GF := GF) (hG := hG) := by
  intro p N j q h
  iintro %Φ Hpre HΦ
  wp_apply bootstrapBackendExistHalf.wp_proofIff hEx p N j q h $$ Hpre as %x ⟨H, %hx⟩
  iapply HΦ
  iframe H
  ipureintro
  exact fun hx0 d b hp hb => (hx d b hp hb).mp hx0

end proof

end EtcdGrove
end Perennial
