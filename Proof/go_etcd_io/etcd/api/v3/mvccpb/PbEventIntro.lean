/-
**A frozen `mvccpb.Event`'s fields, and an `Event` frozen piece by piece** (#37 E3 and E8, for grpc's Watch S-B,
#81 7432493365; 2026-12-05). `eventRoC_fields`: what a reader of a frozen event sees (its type, its two
sub-message pointers read-only, each a frozen `KeyValue` or nil), so that no client unfolds `eventRoC`.
`eventRoC_of_frozen`: the converse, for an event whose fields were frozen one by one after its allocation (mvcc's
per-watcher copies keep `PrevKv` owned until `sendWatch`), its hidden state in `pbMsg` with no unknown fields. In a
module of its own, so that `PbEvent.lean`'s importers are not rebuilt.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.mvccpb.PbEvent

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

namespace EtcdPb

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

open Iris.ProofMode in
/-- **A frozen `Event`'s fields** (#37 E3): not nil, its type and its two sub-message pointers read-only, each
sub-message a frozen `KeyValue` (`optKv`: `kvRoC`, whose fields `kvRoC_fields` gives) or nil. -/
theorem eventRoC_fields (l : Loc) (c : EventC) :
    eventRoC (GF := GF) l c ⊢ ⌜l ≠ null⌝ ∗ ∃ pk pp : Loc, l.[mvccpb.Event, go!"Type"] ↦□ c.type ∗
      l.[mvccpb.Event, go!"Kv"] ↦□ pk ∗ l.[mvccpb.Event, go!"PrevKv"] ↦□ pp ∗
      optKv pk c.kv ∗ optKv pp c.prevKv := by
  unfold eventRoC eventSubs
  iintro ⟨%Hl, Hs, -, -⟩
  isplitr
  · ipureintro; exact Hl
  iexact Hs

open Iris.ProofMode in
/-- **An `Event` frozen piece by piece** (#37 E8): not nil, its type and sub-message pointers read-only, each
sub-message frozen or nil, and its hidden state in `pbMsg` with no unknown fields, is the frozen event holding
exactly those fields. -/
theorem eventRoC_of_frozen (l : Loc) (ty : w32) (pk pp : Loc) (ok op : Option KvC) :
    ⌜l ≠ null⌝ ∗ l.[mvccpb.Event, go!"Type"] ↦□ ty ∗ l.[mvccpb.Event, go!"Kv"] ↦□ pk ∗
      l.[mvccpb.Event, go!"PrevKv"] ↦□ pp ∗ optKv (GF := GF) pk ok ∗ optKv pp op ∗ pbMsg mvccpb.Event l [] ⊢
      eventRoC l ⟨ty, ok, op, []⟩ := by
  unfold eventRoC eventSubs
  iintro ⟨%Hl, H0, H1, H2, Hk, Hp, Hpb⟩
  isplitr
  · ipureintro; exact Hl
  isplitl [H0 H1 H2 Hk Hp]
  · iexists pk, pp
    iframe
  isplitl [Hpb]
  · iexact Hpb
  ipureintro; exact ufWire.nil

end laws

end EtcdPb
end EtcdGrove
end Perennial
