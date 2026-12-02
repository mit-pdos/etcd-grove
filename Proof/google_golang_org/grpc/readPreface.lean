/-
The proof of `grpc.readPreface` (`Spec/google_golang_org/grpc/readPreface.lean`): `readFull` of a
fresh 24-byte slice, then its string compared with `clientPreface`.
-/
module

public import Spec.google_golang_org.grpc.readPreface
public import Spec.google_golang_org.grpc.readFull

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions]

theorem grpc.readPreface.wp_proof (wp_readFull : grpc.readFull.spec (GF := GF) (hG := hG)) :
    grpc.readPreface.spec (GF := GF) (hG := hG) := by
  intro t cn s a la ra P F eof ueof ed em
  wp_start as ⟨#Hc, #Hio, #Heof, #Hueof, #Hed, #Hem, HP, #Hacc⟩
  wp_auto
  wp_apply (wp_slice_make2 (V := w8) (W64 24)) as %b ⟨Hb, Hbcap⟩
  · ipureintro; decide
  try wp_auto
  wp_apply wp_readFull t cn s a la ra b _ P F eof ueof ed $$ [$Hc $Hb $Hio $Heof $Hueof $Hed $HP $Hacc]
    as %err ⟨%got, %bs', HP, Hb, %Hbs, Hres⟩
  icases Hres with (%Hok | ⟨%Hne, #HE, HF⟩)
  · obtain ⟨rfl, rfl⟩ := Hok
    have hl : got.length = 24 := by rw [Hbs.1]; simp
    wp_auto
    wp_apply wp_bytes_to_string b got (DFrac.own 1) $$ Hb as Hb
    try wp_auto
    wp_if_destruct
    · -- the preface
      (try wp_auto)
      iapply HΦ
      ileft
      isplitr
      · ipureintro; rfl
      unfold clientPrefaceBytes
      iexact HP
    · -- not the preface
      have hg : got ≠ clientPrefaceBytes := by assumption
      (try wp_auto)
      iapply HΦ
      iright; ileft
      iexists got
      iframe HP
      ipureintro
      exact ⟨rfl, hl, hg⟩
  · ihave %Hnn := wireReadErr_ne_nil la ra eof ueof ed err $$ [$Hio $Heof $Hueof $HE]
    cases err with
    | nil => exact absurd rfl Hnn
    | ok e =>
      wp_auto
      iapply HΦ
      iright; iright
      iexists got
      iframe HP HE HF
      ipureintro; exact Hnn

end proof

end EtcdGrove
end Perennial
