/-
**The replies whose header is lent** (#81 s8r, W-b, 2026-12-05; coordinator-E #81 7430111726): as
`putRespLent` (`PbPutResponseLent.lean`), for the other replies the apply thread builds and the gRPC layer
fills later (`header.fill`): `CompactionResponse`, `LeaseGrantResponse`, `LeaseRevokeResponse`,
`DeleteRangeResponse`, `RangeResponse`. Each `xLent` is the type's `xRoC` with its header lent
(`optHdrLent`) instead of frozen; `xLent_cells`: the level's frozen cells, if any, agree with it, so they
have its size (`pbCacheSt_store_lent`'s premise).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderLent
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbCompactionResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseGrantResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbLeaseRevokeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `CompactionResponse`'s pointer and scalar fields frozen, its header lent. -/
def compactRespSubsLent (l : Loc) (dqI dqR : DFrac) (c : CompactRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.CompactionResponse, go!"Header"] ↦□ ph ∗ optHdrLent ph dqI dqR c.header)

/-- **A `*CompactionResponse` holding `c`, its header lent.** -/
def compactRespLent (l : Loc) (dqI dqR : DFrac) (c : CompactRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ compactRespSubsLent l dqI dqR c ∗ pbMsg etcdserverpb.CompactionResponse l c.uf ∗
    ⌜ufWire compactRespSchema c.uf⌝)

open Iris.ProofMode in
theorem compactRespLent_cells (l : Loc) (dqI dqR : DFrac) (c : CompactRespC) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.CompactionResponse l c.uf n ⊢
      compactRespLent l dqI dqR c -∗ compactRespLent l dqI dqR c ∗ ⌜n = compactRespSize c⌝ := by
  rw [pbCells_compactResp]
  unfold compactRespCells compactRespLent compactRespSubsLent
  iintro ⟨%c', ⟨%ph', #HH', #Hh'⟩, %hc'⟩ ⟨%Hl, ⟨%ph, #HH, Hh⟩, #Hpb, %Huf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH' HH
  subst e1
  ihave ⟨Hh, %eh⟩ := optHdrLent_agree _ dqI dqR _ _ $$ Hh' Hh
  isplitl
  · isplitr
    · ipureintro; exact Hl
    isplitl
    · iexists _
      iframe HH Hh
    isplitr
    · iexact Hpb
    · ipureintro; exact Huf
  ipureintro
  rw [← hc'.2]
  simp only [compactRespSize, eh, hc'.1]

/-- `LeaseRevokeResponse`'s pointer and scalar fields frozen, its header lent. -/
def leaseRevokeRespSubsLent (l : Loc) (dqI dqR : DFrac) (c : LeaseRevokeRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseRevokeResponse, go!"Header"] ↦□ ph ∗ optHdrLent ph dqI dqR c.header)

/-- **A `*LeaseRevokeResponse` holding `c`, its header lent.** -/
def leaseRevokeRespLent (l : Loc) (dqI dqR : DFrac) (c : LeaseRevokeRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseRevokeRespSubsLent l dqI dqR c ∗ pbMsg etcdserverpb.LeaseRevokeResponse l c.uf ∗
    ⌜ufWire leaseRevokeRespSchema c.uf⌝)

open Iris.ProofMode in
theorem leaseRevokeRespLent_cells (l : Loc) (dqI dqR : DFrac) (c : LeaseRevokeRespC) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseRevokeResponse l c.uf n ⊢
      leaseRevokeRespLent l dqI dqR c -∗ leaseRevokeRespLent l dqI dqR c ∗ ⌜n = leaseRevokeRespSize c⌝ := by
  rw [pbCells_leaseRevokeResp]
  unfold leaseRevokeRespCells leaseRevokeRespLent leaseRevokeRespSubsLent
  iintro ⟨%c', ⟨%ph', #HH', #Hh'⟩, %hc'⟩ ⟨%Hl, ⟨%ph, #HH, Hh⟩, #Hpb, %Huf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH' HH
  subst e1
  ihave ⟨Hh, %eh⟩ := optHdrLent_agree _ dqI dqR _ _ $$ Hh' Hh
  isplitl
  · isplitr
    · ipureintro; exact Hl
    isplitl
    · iexists _
      iframe HH Hh
    isplitr
    · iexact Hpb
    · ipureintro; exact Huf
  ipureintro
  rw [← hc'.2]
  simp only [leaseRevokeRespSize, eh, hc'.1]

/-- `LeaseGrantResponse`'s pointer and scalar fields frozen, its header lent. -/
def leaseGrantRespSubsLent (l : Loc) (dqI dqR : DFrac) (c : LeaseGrantRespC) : IProp GF :=
  iprop(∃ ph : Loc, l.[etcdserverpb.LeaseGrantResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.LeaseGrantResponse, go!"ID"] ↦□ c.id ∗
    l.[etcdserverpb.LeaseGrantResponse, go!"TTL"] ↦□ c.ttl ∗
    l.[etcdserverpb.LeaseGrantResponse, go!"Error"] ↦□ c.error ∗ optHdrLent ph dqI dqR c.header)

/-- **A `*LeaseGrantResponse` holding `c`, its header lent.** -/
def leaseGrantRespLent (l : Loc) (dqI dqR : DFrac) (c : LeaseGrantRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ leaseGrantRespSubsLent l dqI dqR c ∗ pbMsg etcdserverpb.LeaseGrantResponse l c.uf ∗
    ⌜ufWire leaseGrantRespSchema c.uf⌝)

open Iris.ProofMode in
theorem leaseGrantRespLent_cells (l : Loc) (dqI dqR : DFrac) (c : LeaseGrantRespC) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.LeaseGrantResponse l c.uf n ⊢
      leaseGrantRespLent l dqI dqR c -∗ leaseGrantRespLent l dqI dqR c ∗ ⌜n = leaseGrantRespSize c⌝ := by
  rw [pbCells_leaseGrantResp]
  unfold leaseGrantRespCells leaseGrantRespLent leaseGrantRespSubsLent
  iintro ⟨%c', ⟨%ph', #HH', #HI', #HT', #HE', #Hh'⟩, %hc'⟩ ⟨%Hl, ⟨%ph, #HH, #HI, #HT, #HE, Hh⟩, #Hpb, %Huf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH' HH
  subst e1
  ihave %eI := typedPointsto_agree_wand _ _ _ _ _ $$ HI' HI
  ihave %eT := typedPointsto_agree_wand _ _ _ _ _ $$ HT' HT
  ihave %eE := typedPointsto_agree_wand _ _ _ _ _ $$ HE' HE
  ihave ⟨Hh, %eh⟩ := optHdrLent_agree _ dqI dqR _ _ $$ Hh' Hh
  isplitl
  · isplitr
    · ipureintro; exact Hl
    isplitl
    · iexists _
      iframe HH HI HT HE Hh
    isplitr
    · iexact Hpb
    · ipureintro; exact Huf
  ipureintro
  rw [← hc'.2]
  simp only [leaseGrantRespSize, eI, eT, eE, eh, hc'.1]

/-- `DeleteRangeResponse`'s pointer and scalar fields frozen, its header lent. -/
def delRangeRespSubsLent (l : Loc) (dqI dqR : DFrac) (c : DelRangeRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.DeleteRangeResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.DeleteRangeResponse, go!"Deleted"] ↦□ c.deleted ∗
    l.[etcdserverpb.DeleteRangeResponse, go!"PrevKvs"] ↦□ ss ∗ ss ↦*□ ps ∗
    optHdrLent ph dqI dqR c.header ∗ [∗list] p;k ∈ ps;c.prevKvs, kvRoC p k)

/-- **A `*DeleteRangeResponse` holding `c`, its header lent.** -/
def delRangeRespLent (l : Loc) (dqI dqR : DFrac) (c : DelRangeRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ delRangeRespSubsLent l dqI dqR c ∗ pbMsg etcdserverpb.DeleteRangeResponse l c.uf ∗
    ⌜ufWire delRangeRespSchema c.uf⌝)

open Iris.ProofMode in
theorem delRangeRespLent_cells (l : Loc) (dqI dqR : DFrac) (c : DelRangeRespC) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.DeleteRangeResponse l c.uf n ⊢
      delRangeRespLent l dqI dqR c -∗ delRangeRespLent l dqI dqR c ∗ ⌜n = delRangeRespSize c⌝ := by
  rw [pbCells_delRangeResp]
  unfold delRangeRespCells delRangeRespLent delRangeRespSubsLent
  iintro ⟨%c', ⟨%ph', %ss', %ps', #HH', #HD', #HS', #HL', #Hh', #Hk'⟩, %hc'⟩ ⟨%Hl, ⟨%ph, %ss, %ps, #HH, #HD, #HS, #HL, Hh, #Hk⟩, #Hpb, %Huf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH' HH
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HS' HS
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HL' HL
  subst e3
  ihave %eD := typedPointsto_agree_wand _ _ _ _ _ $$ HD' HD
  ihave #Hkf := kvsRoC_fz _ _ $$ Hk
  ihave %eK := kvsFz_agree _ _ _ $$ Hk' Hkf
  ihave ⟨Hh, %eh⟩ := optHdrLent_agree _ dqI dqR _ _ $$ Hh' Hh
  isplitl
  · isplitr
    · ipureintro; exact Hl
    isplitl
    · iexists _, _, _
      iframe HH HD HS HL Hh Hk
    isplitr
    · iexact Hpb
    · ipureintro; exact Huf
  ipureintro
  rw [← hc'.2]
  simp only [delRangeRespSize, eD, eK, eh, hc'.1]

/-- `RangeResponse`'s pointer and scalar fields frozen, its header lent. -/
def rangeRespSubsLent (l : Loc) (dqI dqR : DFrac) (c : RangeRespC) : IProp GF :=
  iprop(∃ (ph : Loc) (ss : GoSlice) (ps : List Loc), l.[etcdserverpb.RangeResponse, go!"Header"] ↦□ ph ∗
    l.[etcdserverpb.RangeResponse, go!"Kvs"] ↦□ ss ∗ ss ↦*□ ps ∗
    l.[etcdserverpb.RangeResponse, go!"More"] ↦□ c.more ∗
    l.[etcdserverpb.RangeResponse, go!"Count"] ↦□ c.count ∗
    optHdrLent ph dqI dqR c.header ∗ [∗list] p;k ∈ ps;c.kvs, kvRoC p k)

/-- **A `*RangeResponse` holding `c`, its header lent.** -/
def rangeRespLent (l : Loc) (dqI dqR : DFrac) (c : RangeRespC) : IProp GF :=
  iprop(⌜l ≠ null⌝ ∗ rangeRespSubsLent l dqI dqR c ∗ pbMsg etcdserverpb.RangeResponse l c.uf ∗
    ⌜ufWire rangeRespSchema c.uf⌝)

open Iris.ProofMode in
theorem rangeRespLent_cells (l : Loc) (dqI dqR : DFrac) (c : RangeRespC) (n : Nat) :
    pbCells (GF := GF) etcdserverpb.RangeResponse l c.uf n ⊢
      rangeRespLent l dqI dqR c -∗ rangeRespLent l dqI dqR c ∗ ⌜n = rangeRespSize c⌝ := by
  rw [pbCells_rangeResp]
  unfold rangeRespCells rangeRespLent rangeRespSubsLent
  iintro ⟨%c', ⟨%ph', %ss', %ps', #HH', #HS', #HL', #HM', #HC', #Hh', #Hk'⟩, %hc'⟩ ⟨%Hl, ⟨%ph, %ss, %ps, #HH, #HS, #HL, #HM, #HC, Hh, #Hk⟩, #Hpb, %Huf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HH' HH
  ihave %e2 := typedPointsto_agree_wand _ _ _ _ _ $$ HS' HS
  subst e1 e2
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ HL' HL
  subst e3
  ihave %eM := typedPointsto_agree_wand _ _ _ _ _ $$ HM' HM
  ihave %eC := typedPointsto_agree_wand _ _ _ _ _ $$ HC' HC
  ihave #Hkf := kvsRoC_fz _ _ $$ Hk
  ihave %eK := kvsFz_agree _ _ _ $$ Hk' Hkf
  ihave ⟨Hh, %eh⟩ := optHdrLent_agree _ dqI dqR _ _ $$ Hh' Hh
  isplitl
  · isplitr
    · ipureintro; exact Hl
    isplitl
    · iexists _, _, _
      iframe HH HS HL HM HC Hh Hk
    isplitr
    · iexact Hpb
    · ipureintro; exact Huf
  ipureintro
  rw [← hc'.2]
  simp only [rangeRespSize, eM, eC, eK, eh, hc'.1]

end defs

end EtcdPb

end EtcdGrove
end Perennial
