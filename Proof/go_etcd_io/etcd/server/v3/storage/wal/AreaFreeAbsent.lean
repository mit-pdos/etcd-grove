/- Lean-first (no Rocq counterpart).

# The WAL name is free in the program's part of the area once the client holds `dir`'s absence

(2026-12-11, d4 decision "Create: error-free (a)", E1.) `walAreaResFree jr nm` (`CreateFree.lean`: `nm` in the
program's area claim, nothing there, not registered) is what `wal.Create.specNE` starts from. A client that holds
`walAbsentI dir i` (the WAL store after `Discard`'s commit, `wal.Discard.spec`'s update: `walAbsentI dir (ic + 2)`)
and the program's `walAreaRes jr` has it: the invariant's `AbsentNone` (`walInvBody_absent`) and the registration's
`split_absent` (a registered name has a WAL). The developer invariant: I-W (the WAL directory, `wal.go:102-115`:
`Create` starts where `Exist` finds no WAL).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateAbsent
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateFree

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
  [W : WalGS GF]

/-- `walInvBody_absent` with the name not registered (`split_absent`). -/
theorem walInvBody_absentW (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (s : AbsDiskState) (N : NameSet) (dq : DFrac) (h : NamesH) (Wn : List GoString) (dir nm : GoString)
    (hin : InArea r dir nm) (hN0 : N.Mem nm ∨ nm ∈ Wn) (hsw : s.wal !! dir = none) {Em : CoPset}
    (hE : ↑osShN ⊆ Em) :
    ⊢ walInvBody (L := L) (W := W) C Mr R jr r s -∗ osSharedInv (L := L) R -∗
      osNames (L := L) jr N dq h -∗ walSplitFrag (W := W) Wn ={Em}=∗
      walInvBody (L := L) (W := W) C Mr R jr r s ∗ osNames (L := L) jr N dq h ∗ walSplitFrag (W := W) Wn ∗
        ⌜N.Mem nm ∧ h.cur !! nm = none ∧ nm ∉ Wn⌝ := by
  iintro Hb #Hsi H Hsf
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, %hr, Hcl, #Hn, HF, %hwo, %hwc, ⟨%CR, HCRa, %hCR⟩, Ht, %hab,
    %hwn, Hpk, ⟨%K, %cc, HK, Hcc, %hdk⟩, %hAt, Hnms, %Hbd⟩
  icases walNamesRes_splitOk (L := L) (W := W) R jr r Ls Wn $$ Hnms Hsf with ⟨Hnms, Hsf, %hW⟩
  have hnW : nm ∉ Wn := split_absent hwo hW (hr ▸ hin) hsw
  have hN : N.Mem nm := hN0.resolve_right hnW
  imod osClaims_keys R jr N _ h _ (nameSet_ne_empty hN) hE $$ Hsi H Hcl with ⟨H, Hcl, %hkeys⟩
  obtain ⟨N1, h1, hm1, hN1⟩ := hwc nm hin.1
  obtain ⟨rfl, rfl⟩ := hkeys ((jr, N1, h1), _) (List.mem_map_of_mem hm1) rfl nm hN hN1
  have hnone : h1.cur !! nm = none :=
    (hab.1 dir nm (hr ▸ hin) hsw).1 N1 h1 hm1 hN1
  imodintro
  iframe H Hsf
  isplitl
  · iexists Ls, cl, n, F
    iframe Hg Hcl Hn HF Ht Hpk
    isplitr; · ipureintro; exact hr
    isplitr; · ipureintro; exact hwo
    isplitr; · ipureintro; exact hwc
    isplitl [HCRa]
    · iexists CR; iframe HCRa; ipureintro; exact hCR
    isplitr; · ipureintro; exact hab
    isplitr; · ipureintro; exact hwn
    isplitl [HK Hcc]
    · iexists K, cc; iframe HK Hcc; ipureintro; exact hdk
    iframe Hnms; ipureintro; exact ⟨hAt, Hbd⟩
  · ipureintro; exact ⟨hN, hnone, hnW⟩


/-- **`walAreaRes jr` is `walAreaResFree jr nm` while the client holds `dir`'s absence** (see the file header), at a
program step (`notCrashed`), at any mask holding the WAL's and the shared tree's invariants. -/
theorem walAreaRes_free_of_absentI (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (dir nm : GoString) (i : Nat) (hin : InArea r dir nm) (E : CoPset) (hE : ↑walN ⊆ E)
    (hE2 : ↑osShN ⊆ E \ ↑walN) :
    ⊢ walInv (L := L) (W := W) C Mr R jr r -∗ osSharedInv (L := L) R -∗
      notCrashed (hC := L.goose_crashGS) -∗ walAbsentI (W := W) dir i -∗ walAreaRes (L := L) (W := W) jr ={E}=∗
      notCrashed (hC := L.goose_crashGS) ∗ walAbsentI (W := W) dir i ∗ walAreaResFree (L := L) (W := W) jr nm := by
  iintro #Hinv #Hsi Hnc Hab Hres
  iunfold walAreaRes at Hres
  icases Hres with ⟨%N, %h, %cl, %Wn, H, Hsf, %a1, %a2, Hc, %a3, %a4⟩
  imod walInv_step C Mr R jr r
    iprop(osSharedInv (L := L) R ∗ walAbsentI (W := W) dir i ∗ osNames (L := L) jr N (DFrac.own (1 : Qp).half) h ∗
      walSplitFrag (W := W) Wn)
    iprop(walAbsentI (W := W) dir i ∗ osNames (L := L) jr N (DFrac.own (1 : Qp).half) h ∗ walSplitFrag (W := W) Wn ∗
      ⌜N.Mem nm ∧ h.cur !! nm = none ∧ nm ∉ Wn⌝)
    E hE (fun s => by
      iintro Hb ⟨#Hsi, Hab, H, Hsf⟩
      unfold walAbsentI walDirIsI
      icases Hab with ⟨%M, %I, HM, HI, %HMd, %hinc⟩
      iunfold walInvBody at Hb
      icases Hb with ⟨%Ls, %cl, %n, %F, Hg, Hrest⟩
      icases walOwn_agree s M $$ Hg HM with %HMs
      have hsd : s.wal !! dir = none := by
        have := HMs dir; rw [(walOptLe_none_iff _).1 HMd] at this; exact (walOptLe_none_iff _).1 this
      ihave Hb : walInvBody (L := L) (W := W) C Mr R jr r s $$ [Hg Hrest]
      · unfold walInvBody; iexists Ls, cl, n, F; iframe
      imod walInvBody_absentW C Mr R jr r s N _ h Wn dir nm hin (a1 nm hin.1) hsd hE2 $$ Hb Hsi H Hsf
        with ⟨Hb, H, Hsf, %hn⟩
      imodintro
      iframe Hb H Hsf
      isplitl [HM HI]
      · iexists M, I; iframe HM HI; ipureintro; exact ⟨HMd, hinc⟩
      ipureintro; exact hn)
    $$ Hinv Hnc [Hab H Hsf] with ⟨Hnc, Hab, H, Hsf, %hf⟩
  · iframe; iexact Hsi
  imodintro
  iframe Hnc Hab
  iunfold walAreaResFree
  iexists N, h, cl, Wn
  iframe H Hsf Hc
  ipureintro; exact ⟨a1, a2, a3, a4, hf⟩

end iris

end WalFs
end EtcdGrove
end Perennial

end
