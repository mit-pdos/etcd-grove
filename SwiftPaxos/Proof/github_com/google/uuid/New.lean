/-
`uuid.New()` returns some `UUID` (`github_com.google.uuid.New.spec`, `SwiftPaxos/Proof/github_com/
imdea_software/swiftpaxos/lib/LibSpecs.lean`), **proved** from google/uuid v1.3.1's code (translated
from the real module since 2026-12-02, Perennial's crypto/rand plan §9): `New` is
`Must(NewRandom())`; `NewRandom` finds `poolEnabled` false and calls `NewRandomFromReader(rander)`
(uuid's fact, `Base.lean`: `poolEnabled ↦□ false`, `rander ↦□` the default reader), which reads
16 bytes into a local `UUID` with `io.ReadFull(r, uuid[:])`; the default reader keeps the reader
contract with no error (`crypto.internal.rand.wp_defaultReader_readerOk`), so `io.ReadFull`
returns `16, nil` (`io.ReadFull.spec`'s `readFullRes`), the error branch is unreachable, and it sets
the version and variant bits and returns the UUID with a `nil` error, which `Must` returns. (Until
2026-12-02 proved over uuid's model, models/uuid, whose `NewRandom` drew its bytes from goose's
`primitive.RandomUint64`; a trust-boundary axiom from dsv-fix4, mit-pdos/etcd-grove#49 fix 4,
until dsv-retire-2.)
-/
module

public import SwiftPaxos.Proof.github_com.imdea_software.swiftpaxos.lib.LibSpecs
public import SwiftPaxos.Proof.github_com.google.uuid.Base
public import Perennial.Proof.io.Link
public import Perennial.Proof.crypto.internal.rand.Results
public import Perennial.Proof.crypto.sha1.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp netShaExts_hasClock

section proof
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : github_com.google.uuid.Assumptions]

/-- A byte load from a `[16]byte` array, at an index in range. -/
theorem github_com.google.uuid.load_byte (a : Loc) (vs : List w8) (hvs : vs.length = 16) (i : w64)
    (hi : 0 ≤ sint.Z i ∧ sint.Z i < 16) :
    {{ (a ↦ (array.mk 16 vs : GoArray w8 16) : IProp GF) }}
      (App (Val (GoInstruction (GoLoad go.byte))) (Val #(arrayIndexRef w8 (sint.Z i) a)))
    {{ (b : w8), RET #b; a ↦ (array.mk 16 vs : GoArray w8 16) }} := by
  have hlt : (sint.Z i).toNat < vs.length := by omega
  iintro %Φ Ha HΦ
  iapply (crypto.sha1.wp_load_array_elem_int a 16 vs (sint.Z i) (vs[(sint.Z i).toNat]'hlt) hi.1
    (List.getElem?_eq_getElem hlt)) $$ [Ha]
  · iexact Ha
  iintro !> Ha
  iapply HΦ $$ Ha

/-- A byte store into a `[16]byte` array, at an index in range: the array keeps its length. -/
theorem github_com.google.uuid.store_byte (a : Loc) (vs : List w8) (hvs : vs.length = 16) (i : w64)
    (hi : 0 ≤ sint.Z i ∧ sint.Z i < 16) (b : w8) :
    {{ (a ↦ (array.mk 16 vs : GoArray w8 16) : IProp GF) }}
      (App (Val (GoInstruction (GoStore go.byte))) (Val (PairV #(arrayIndexRef w8 (sint.Z i) a) #b)))
    {{ RET #(); ∃ vs' : List w8, a ↦ (array.mk 16 vs' : GoArray w8 16) ∗ ⌜vs'.length = 16⌝ }} := by
  iintro %Φ Ha HΦ
  iapply (crypto.sha1.wp_store_array_elem_int a 16 vs (sint.Z i) ⟨hi.1, by omega⟩ b) $$ [Ha]
  · iexact Ha
  iintro !> Ha
  iapply HΦ
  iexists _
  iframe Ha
  ipureintro
  rw [List.length_set]; exact hvs

/-- `NewRandomFromReader(r)` on the default reader (`crypto/rand.Reader`'s value): some `UUID`, with a
`nil` error (`io.ReadFull` of 16 bytes from it returns `16, nil`). -/
theorem github_com.google.uuid.NewRandomFromReader.wp_proofDefault :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.google.uuid }}
      (App (Val (@! github_com.google.uuid.NewRandomFromReader)) (Val #crypto.internal.rand.defaultReader))
    {{ (u : github_com.google.uuid.UUID), RET (PairV #u #(interface.nil : GoInterface)); True }} := by
  wp_start as #Hpkg
  ihave #Hro := crypto.internal.rand.wp_defaultReader_readerOk $$ []
  · iPkgInit
  ihave Hio := io.isInit_access $$ []
  · iPkgInit
  icases Hio with ⟨-, -, -, -, HEOF, HUEOF, -⟩
  iunfold errors.newVar at HEOF
  iunfold errors.newVar at HUEOF
  icases HEOF with ⟨%xeof, #HEOF, -⟩
  icases HUEOF with ⟨%xueof, #HUEOF, -⟩
  wp_auto
  have hz16 : (_root_.Perennial.zero_val (GoArray w8 16)) = array.mk 16 (List.replicate 16 (W8 0)) := rfl
  rw [hz16]
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ uuid
  have e0 : arrayIndexRef w8 (sint.Z (W64 0)) uuid_ptr = uuid_ptr := by
    rw [show sint.Z (W64 0) = 0 by rfl]; exact go.arrayIndexRef_0 _ _
  rw [e0, show W64 16 - W64 0 = W64 (16 : Int) by rfl]
  ihave Hs := crypto.sha1.slice_of_array_int uuid_ptr 16 ⟨by omega, by omega⟩ _ _ (W64 (16 : Int))
    (by decide) $$ uuid
  unfold crypto.internal.rand.defaultReader
  wp_apply (io.wp_ReadFull crypto.internal.rand.defaultReaderOk (fun _ _ => True) (fun _ => emp)
      (fun _ _ => iprop(False)) [] _ _ _ _) $$ [$Hs] as %n %err ⟨%ys, %Hn, Hb, -, #Hres⟩
  · iframe Hro HEOF HUEOF
    ipureintro; intros; trivial
  unfold io.readFullRes
  icases Hres with (%Hok | ⟨%e, -, #Hf⟩)
  · obtain ⟨Hys, rfl⟩ := Hok
    simp only [List.length_replicate] at Hys
    rw [Hys, List.drop_replicate, Nat.sub_self, List.replicate_zero, List.append_nil]
    ihave uuid := crypto.sha1.array_of_slice_int uuid_ptr 16 ⟨by omega, by omega⟩ _ _ _ Hnn $$ Hb
    wp_auto
    wp_apply (github_com.google.uuid.load_byte uuid_ptr ys Hys (W64 6) ⟨by decide, by decide⟩) $$ [uuid]
      as %b6 uuid
    · iexact uuid
    try wp_auto
    wp_apply (github_com.google.uuid.store_byte uuid_ptr ys Hys (W64 6) ⟨by decide, by decide⟩) $$ [uuid]
      as ⟨%vs3, uuid, %Hvs3⟩
    · iexact uuid
    try wp_auto
    wp_apply (github_com.google.uuid.load_byte uuid_ptr vs3 Hvs3 (W64 8) ⟨by decide, by decide⟩) $$ [uuid]
      as %b8 uuid
    · iexact uuid
    try wp_auto
    wp_apply (github_com.google.uuid.store_byte uuid_ptr vs3 Hvs3 (W64 8) ⟨by decide, by decide⟩) $$ [uuid]
      as ⟨%vs4, uuid, %Hvs4⟩
    · iexact uuid
    try wp_auto
    iapply HΦ
    itrivial
  · iexfalso; iexact Hf

/-- `NewRandom()`: some `UUID`, with a `nil` error (`poolEnabled` is false: the reader's branch, on
`rander`, the default reader). -/
theorem github_com.google.uuid.NewRandom.wp_proofSpec :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.google.uuid }}
      (App (Val (@! github_com.google.uuid.NewRandom)) (Val #()))
    {{ (u : github_com.google.uuid.UUID), RET (PairV #u #(interface.nil : GoInterface)); True }} := by
  wp_start as #Hpkg
  ihave Hi := github_com.google.uuid.isInitialized_access $$ Hpkg
  icases Hi with ⟨#Hr, #Hpe⟩
  wp_auto
  wp_apply github_com.google.uuid.NewRandomFromReader.wp_proofDefault as %u -
  try wp_auto
  iapply HΦ
  itrivial

/-- `Must(u, nil)` returns `u`. -/
theorem github_com.google.uuid.Must.wp_proofSpecNil (u : github_com.google.uuid.UUID) :
    {{ (True : IProp GF) }}
      (App (App (Val (@! github_com.google.uuid.Must)) (Val #u)) (Val #(interface.nil : GoInterface)))
    {{ RET #u; True }} := by
  wp_start
  wp_auto
  iapply HΦ
  itrivial

/-- `New()`: some `UUID` (the file header). -/
theorem github_com.google.uuid.New.wp_proof : github_com.google.uuid.New.spec (GF := GF) := by
  wp_start as #Hpkg
  wp_auto
  wp_apply github_com.google.uuid.NewRandom.wp_proofSpec as %u -
  try wp_auto
  wp_apply github_com.google.uuid.Must.wp_proofSpecNil
  try wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
