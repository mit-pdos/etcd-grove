/-
**`PbCodecOk` at `walpb.Snapshot`'s registered instance** (#37 S5, 2026-12-03): the contract
`pbRegistryOk` claims of every registered type (`PbCodecOk.lean`), proved at `pbSnapC` (`PbSnapshot.lean`)
from its generated methods' proved specs (`walpb/Snapshot__PbModel*.lean`), as `walpb.Record`'s
(`pbRecordC_codecOk`) and `raftpb.HardState`'s (`pbHsC_codecOk`); the first registered type with a message
field. The size-cache witness is `snapCodecFresh`: `snapFresh` (the flag of the snapshot's `pbMsg` invariant set to its size,
and its conf state's to the conf state's, left by the uncached `PbModelSize`; the carriers
`pbLevelCells_walSnapshot` and raft's `pbLevelCells_confState`), with `sync/atomic`'s initialization
(a cached append reads the conf state's cache atomically); the decoded snapshot's size bound is
`wsnapDecodeC_size` (at most twice its bytes, `PbSnapshotDecSize.lean`); the round trip
`wsnapDecodeC_snapEnc` (`PbSnapshotDecCore.lean`). Closed over the linked method proofs (the WAL's `Link`) in
`PbSnapshotCodecOkLinked.lean`.
-/
module

public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotDecSize
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelSize
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelAppend
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelIsInit
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelIsNil
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelUnmarshal
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot__PbModelClone

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3 WalEnc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [google_golang_org.protobuf.proto.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

theorem pbSnapC_blank (l : Loc) :
    (pbSnapC (GF := GF)).data.blank l =
      iprop(l ↦ (zero_val go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot)) := rfl

theorem pbSnapC_ufValid (c : WalSnapC) :
    (pbSnapC (GF := GF)).data.ufValid c ↔ ∀ p ∈ c.levels, ufWire p.1 p.2 := Iff.rfl

/-- A decoded snapshot's unknown fields, at both levels, are as the decoder leaves them. -/
theorem wsnapDecodeC_levels {bs : List w8} {c : WalSnapC} (h : wsnapDecodeC bs = some c) :
    ∀ p ∈ c.levels, ufWire p.1 p.2 := by
  have hu := wsnapDecodeC_uf h
  have hcu : wsnapUfOk c := wsnapDecodeInto_ufOk h (by intro w hw; simp [wsnapEmpty] at hw)
  intro p hp
  rcases hc : c.confState with _ | w
  · simp only [WalSnapC.levels, hc, List.mem_singleton] at hp
    subst hp; exact hu
  · simp only [WalSnapC.levels, hc, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hu
    · exact hcu w hc

/-- **`PbCodecOk`'s witness at `pbSnapC`**: the snapshot fresh (`snapFresh`), and `sync/atomic`
initialized. A cached `PbModelAppend` of a snapshot reads its conf state's size cache (an atomic load), and
`PbFreshOk`'s append takes no package's initialization; the uncached `PbModelSize` that leaves the witness
has it. -/
def snapCodecFresh (l : Loc) (c : WalSnapC) : IProp GF :=
  iprop(snapFresh l c ∗ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic)

instance snapCodecFresh_persistent (l : Loc) (c : WalSnapC) :
    Persistent (snapCodecFresh (GF := GF) l c) := by
  unfold snapCodecFresh; infer_instance

set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **`walpb.Snapshot`'s generated methods meet `PbCodecOk`** (see the file header). -/
theorem pbSnapC_codecOk
    (wp_Size : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.spec (GF := GF) (hG := hG))
    (wp_Append : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelAppend.spec
      (GF := GF) (hG := hG))
    (wp_IsInit : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsInit.spec
      (GF := GF) (hG := hG))
    (wp_IsNil : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelIsNil.spec
      (GF := GF) (hG := hG))
    (wp_Unmarshal : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelUnmarshal.spec
      (GF := GF) (hG := hG))
    (wp_Clone : go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelClone.spec
      (GF := GF) (hG := hG)) :
    PbCodecOk (pbSnapC (GF := GF)) := by
  unfold PbCodecOk PbFreshOk
  simp only [pbSnapC_ty, pbSnapC_roC, pbSnapC_blank, pbSnapC_size]
  refine ⟨by go_type_set, by go_type_set, snapCodecFresh,
    ⟨fun l c => snapCodecFresh_persistent l c, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- PbModelSize(true), fresh: the size
  · intro l (c : WalSnapC) hsz
    wp_start_folded as ⟨#Hro, #Hfr⟩
    iunfold snapCodecFresh at Hfr
    icases Hfr with ⟨#Hfr, #Hat⟩
    wp_apply (wp_Size l c true true (fun _ => rfl)) $$ [$Hat $Hro] as %n ⟨%Hn, -⟩
    · simp only [↓reduceIte]
      iexact Hfr
    iapply HΦ
    ipureintro; exact Hn hsz
  -- PbModelAppend(b, true), fresh: the encoding
  · intro l (c : WalSnapC) b bs _ hlen
    wp_start_folded as ⟨#Hro, #Hfr, Hb, Hcap⟩
    iunfold snapCodecFresh at Hfr
    icases Hfr with ⟨#Hfr, #Hat⟩
    ihave #Hfr' : iprop(if true then snapFresh l c else True) $$ []
    · simp only [↓reduceIte]
      iexact Hfr
    wp_apply (wp_Append l c b bs true true (by omega)) $$ [$Hat $Hro $Hfr' $Hb $Hcap] as %b' %err Hr
    icases Hr with (⟨%Herr, Hb', Hcap', Hk⟩ | %Herr)
    · subst Herr
      iapply HΦ
      iframe
    · exact Herr.elim
  -- PbModelSize(false): the size, and the snapshot fresh
  · intro l (c : WalSnapC)
    wp_start_folded as #Hro
    ihave #Hat : isPkgInit (PROP := IProp GF) pkg_id.sync.atomic $$ []
    · iPkgInit
    wp_apply (wp_Size l c false false (fun h => h)) $$ [$Hat $Hro] as %n ⟨%Hn, Hfr⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    iapply HΦ
    isplitr
    · ipureintro; exact Hn
    · iintro %h
      iunfold snapCodecFresh
      iframe Hat
      iapply Hfr
      ipureintro; first | exact ⟨rfl, h⟩ | exact h
  -- PbModelIsInit()
  · intro l (c : WalSnapC)
    wp_start_folded as #Hro
    wp_apply (wp_IsInit l)
    iapply HΦ
    ipureintro; intro _; rfl
  -- PbModelIsNil()
  · intro l (c : WalSnapC)
    wp_start_folded as #Hro
    wp_apply (wp_IsNil l)
    iapply HΦ
    ipureintro; intro h; simpa using h
  -- PbModelUnmarshal(b)
  · intro b bs dq l
    wp_start_folded as ⟨Hl, Hb⟩
    ihave %Hlen := ownSlice_len _ _ _ $$ Hb
    have hbl : bs.length < 2 ^ 63 := by rw [Hlen.1]; word
    wp_apply (wp_Unmarshal l _ b dq bs) $$ [$Hl $Hb] as %err ⟨Hb, Hr⟩
    iapply HΦ
    iframe Hb
    -- the round trip: an encoding with valid unknown fields decodes back to its content
    have hrt : ∀ c₀ : WalSnapC, (∀ p ∈ c₀.levels, ufWire p.1 p.2) → bs = snapEnc c₀ →
        wsnapDecodeC bs = some c₀ := by
      intro c₀ hu he
      subst he
      refine wsnapDecodeC_snapEnc c₀ hu ?_
      intro w hw
      have h1 := walSnapSize_cs_le c₀ w hw
      rw [← csEnc_length] at h1
      have h2 : walSnapSize c₀ = (snapEnc c₀).length := rfl
      omega
    cases hc : wsnapDecodeC bs with
    | none =>
      simp only
      icases Hr with ⟨%e, %Herr, -⟩
      isplitr
      · ipureintro
        rintro ⟨c₀, -, hu, he⟩
        rw [hrt c₀ ((pbSnapC_ufValid (GF := GF) c₀).1 hu) he] at hc
        cases hc
      · iintro %h
        exfalso
        rw [Herr] at h
        simp [interface.mkOk] at h
    | some c =>
      simp only
      icases Hr with ⟨%Herr, Hm⟩
      isplitr
      · ipureintro; intro _; exact Herr
      iintro %_
      iexists c
      isplitl [Hm]
      · simp only [pbSnapC_decC]; iexact Hm
      ipureintro
      refine ⟨?_, ?_, ?_, ?_⟩
      · show snapDecode bs = some c.model
        simp only [snapDecode, hc, Option.map_some]
      · exact wsnapDecodeC_size hc
      · exact (pbSnapC_ufValid (GF := GF) c).2 (wsnapDecodeC_levels hc)
      · intro c₀ _ hu he
        rw [hrt c₀ ((pbSnapC_ufValid (GF := GF) c₀).1 hu) he] at hc
        cases hc; rfl
  -- PbModelClone()
  · intro l (c : WalSnapC)
    wp_start_folded as #Hro
    ihave %Hu := snapRoC_uf l c $$ Hro
    ihave %Hnn := snapRoC_ne l c $$ Hro
    have hu0 : ufWire walSnapSchema c.uf := Hu (walSnapSchema, c.uf) (by simp [WalSnapC.levels])
    have hcu : wsnapUfOk c := by
      intro w hw
      rw [Option.mem_def] at hw
      exact Hu (csSchema, w.uf) (by simp [WalSnapC.levels, hw])
    iapply wp_fupd
    wp_apply (wp_Clone l c) $$ [Hro] as %i Hi
    · iright; iexact Hro
    rw [ite_eq_right_iff.mpr (fun h => absurd h Hnn)]
    icases Hi with ⟨%l', %Hi, Hst⟩
    subst Hi
    imod (wsnapDecSt_freeze l' c hu0 hcu) $$ Hst with Hown
    imodintro
    iapply HΦ
    iexists c
    isplitl [Hown]
    · simp only [pbSnapC_decC]; iexact Hown
    ipureintro
    exact ⟨rfl, (pbSnapC_ufValid (GF := GF) c).2 Hu, fun _ => rfl⟩

end proof

end EtcdGrove
end Perennial
