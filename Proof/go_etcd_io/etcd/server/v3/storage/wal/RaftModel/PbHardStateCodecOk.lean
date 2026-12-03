/-
**`PbCodecOk` at `raftpb.HardState`'s registered instance** (#37 S5, 2026-12-03): the contract
the generic `proto` specs take (`PbCodecOk.lean`; until #37 S5 the axiom `pbRegistryOk` claimed it of every
registered type), proved at `pbHsC` (`PbHardState.lean`)
from its generated methods' proved specs (`Proof/go_etcd_io/raft/v3/raftpb/HardState__PbModel*.lean`), as
`raftpb.Entry`'s (`pbEntryC_codecOk`, `Proof/go_etcd_io/raft/v3/PbEntryCodecOk.lean`). The size-cache
witness is `hsFresh` (the flag of raft's `pbMsg` invariant set to the hard state's size, left by the
uncached `PbModelSize`; `HardState`'s carrier, `PbLevelCells.lean`); the decoded hard state's size bound
is `hsDecodeC_size` (at most its bytes, `PbHardStateDecSize.lean`); the round trip `hsDecodeC_hsEnc`
(`PbHardState.lean`). Closed over the linked method proofs (the WAL's `Link`, which links
`raftpb.HardState`'s `PbModel*` methods) in `PbHardStateCodecOkLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateDecSize
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelSize
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelAppend
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelIsInit
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelIsNil
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelUnmarshal
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelClone

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

theorem pbHsC_blank (l : Loc) :
    (pbHsC (GF := GF)).data.blank l = iprop(l ↦ (zero_val raftpb.HardState)) := rfl

theorem pbHsC_ufValid (c : WalHsC) :
    (pbHsC (GF := GF)).data.ufValid c ↔ ufWire hsSchema c.uf := by
  show (∀ q ∈ [(hsSchema, c.uf)], ufWire q.1 q.2) ↔ _
  simp

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`raftpb.HardState`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbHsC_codecOk
    (wp_Size : raftpb.HardState.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : raftpb.HardState.PbModelAppend.spec (GF := GF) (hG := hG))
    (wp_IsInit : raftpb.HardState.PbModelIsInit.spec (GF := GF) (hG := hG))
    (wp_IsNil : raftpb.HardState.PbModelIsNil.spec (GF := GF) (hG := hG))
    (wp_Unmarshal : raftpb.HardState.PbModelUnmarshal.spec (GF := GF) (hG := hG))
    (wp_Clone : raftpb.HardState.PbModelClone.spec (GF := GF) (hG := hG)) :
    PbCodecOk (pbHsC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbHsC_ty, pbHsC_roC, pbHsC_blank, pbHsC_size]
  refine ⟨by go_type_set, by go_type_set, hsFresh,
    ⟨fun l c => hsFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : WalHsC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c true true) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn (Or.inr rfl) hsz
  -- PbModelAppend(b, true)
  · intro l (c : WalHsC) b bs _ _
    wp_start_folded as ⟨#Hro, -, Hb, Hcap⟩
    wp_apply (wp_Append l c b bs true) $$ [$Hro $Hb $Hcap] as %b' ⟨Hb', Hcap', Hk⟩
    iapply HΦ
    iframe
  -- PbModelSize(false): the size, and the hard state fresh
  · intro l (c : WalHsC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn (Or.inl rfl)
    · iintro %h
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelIsInit()
  · intro l (c : WalHsC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : WalHsC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    wp_apply (wp_Unmarshal l _ b dq bs) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    -- the round trip: an encoding with valid unknown fields decodes back to its content
    have hrt : ∀ c₀ : WalHsC, ufWire hsSchema c₀.uf → bs = hsEnc c₀ → hsDecodeC bs = some c₀ := by
      intro c₀ hu he
      subst he
      exact hsDecodeC_hsEnc c₀ hu
    cases hc : hsDecodeC bs with
    | none =>
      simp only
      icases Hr with %Herr
      isplitr
      · ipureintro
        rintro ⟨c₀, -, hu, he⟩
        rw [hrt c₀ ((pbHsC_ufValid c₀).1 hu) he] at hc
        cases hc
      · iintro %h
        exact absurd h Herr
    | some c =>
      simp only
      icases Hr with ⟨%Herr, Hm⟩
      isplitr
      · ipureintro; intro _; exact Herr
      iintro %_
      iexists c
      isplitl [Hm]
      · simp only [pbHsC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show hsDecode bs = some c.model
        simp only [hsDecode, hc, Option.map_some]
      · have := hsDecodeC_size hc
        show hsSize c ≤ 2 * bs.length
        omega
      · exact (pbHsC_ufValid c).2 (hsDecodeC_uf hc)
      · intro c₀ _ hu he
        rw [hrt c₀ ((pbHsC_ufValid c₀).1 hu) he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : WalHsC)
    wp_start_folded as #Hro
    ihave %Hnn : ⌜l ≠ null ∧ ufWire hsSchema c.uf⌝ $$ [Hro]
    · ihave %Hu := hsRoC_uf l c $$ Hro
      iunfold hsRoC at Hro
      iunfold hsCells at Hro
      icases Hro with ⟨⟨%pt, %pv, %pc, %Hl, -⟩, -⟩
      ipureintro; exact ⟨Hl, Hu⟩
    obtain ⟨Hnn, Hu⟩ := Hnn
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hown⟩
    subst Hi
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbHsC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbHsC_ufValid c).2 Hu, fun _ => rfl⟩

end proof

end EtcdGrove
end Perennial
