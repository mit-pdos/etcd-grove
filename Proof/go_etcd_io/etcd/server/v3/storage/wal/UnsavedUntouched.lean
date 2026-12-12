/- Lean-first (no Rocq counterpart).

# The reader on an untouched, not torn WAL (U1 of the ledger's "hNS H7 vse-wo", pure)

A WAL `Create` wrote and no `Save` wrote a record to (`walNzH d.H = []`) whose tail is not torn (`¬ TailTorn`) reads `Create`'s three
records, then a pending run of entry records, and nothing else (`walReadFiles_running_end_no0`, no record of type 0 by
`readFiles_typ'`). So `Unsaved`'s `(false, nil)` arms (a state or drop record, a snapshot above index 0, a non-entry
record the reader accepts after an entry record) cannot occur there: on an untouched WAL they need `TailTorn`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedFreshDec
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllEnd
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllInv

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **The records of an untouched WAL's reader**: `Create`'s, then a pending entry run. -/
def UntRecs (Mr : WalMarshal) (md : List w8) (R : List WalRec) : Prop :=
  ∃ c es, R = recsOf walCodec Mr md [] ++ chainRecs walCodec c (pendDs Mr es)

/-- A pending run's records are entry records. -/
theorem chainRecs_pend_typ (Mr : WalMarshal) (c : w32) (es : List EntryM) :
    ∀ x ∈ chainRecs walCodec c (pendDs Mr es), x.typ = entryType := by
  intro x hx
  have hm : (x.typ, x.data) ∈ (chainRecs walCodec c (pendDs Mr es)).map (fun r => (r.typ, r.data)) :=
    List.mem_map_of_mem (f := fun r => (r.typ, r.data)) hx
  rw [chainRecs_map] at hm
  simp only [pendDs, List.mem_map] at hm
  obtain ⟨e, -, he⟩ := hm
  simp only [Prod.mk.injEq] at he
  exact he.1.symm

/-- **Untouched and not torn, the reader reads `Create`'s records and a pending entry run.** -/
theorem untouched_recs {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD walCodec Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream walCodec Mr d lay.cuts lay.cuts.length).length)
    (hH : walNzH d.H = []) (hnt : ¬ TailTorn walCodec Mr d lay) (bss : List (List w8))
    (hbs : bss = lay.segs.map segImg) :
    UntRecs Mr d.metadata (rdRest walCodec bss 0 0#32).recs := by
  have h0 := readFiles_typ' walCodec_ok hab hex hwr 0 lay.segs List.drop_zero hab.nonempty bss hbs hnt
  have hkk : 0 < lay.segs.length := List.length_pos_iff.2 hab.nonempty
  obtain ⟨es, -, hrec, -⟩ := walReadFiles_running_end_no0 walCodec_ok hab hex hwr 0 hkk (by
    intro r hr
    apply h0 r
    rw [rdRest_start, hbs]
    rw [List.drop_zero] at hr
    exact hr)
  have hf0 := (fresh_one_seg hab hH).1
  have e1 : segsOf (histM d) lay.cuts = [histM d] := fresh_segsOf hab hH
  have e2 : recsOfSegs walCodec Mr d.metadata ([] : List WalHist) = [] := rfl
  rw [List.drop_zero, e1, hf0, Nat.add_zero, List.take_zero, e2, List.length_nil, List.drop_zero,
    recsOfSegs_single, recsOf_zero walCodec Mr _ (histM_zero hH)] at hrec
  rw [rdRest_start, hbs]
  exact ⟨_, es, hrec⟩

/-- **Where a record of an untouched WAL's reader comes from**: `Create`'s records, or an entry record. -/
theorem untRecs_mem {Mr : WalMarshal} {md : List w8} {R : List WalRec} (hR : UntRecs Mr md R) {x : WalRec}
    (hx : x ∈ R) : x ∈ recsOf walCodec Mr md [] ∨ x.typ = entryType := by
  obtain ⟨c, es, rfl⟩ := hR
  rcases List.mem_append.1 hx with h | h
  · exact Or.inl h
  · exact Or.inr (chainRecs_pend_typ Mr c es x h)

/-- **An untouched WAL's record types**: `Create`'s CRC, metadata, snapshot, or an entry. -/
theorem untRecs_typ {Mr : WalMarshal} {md : List w8} {R : List WalRec} (hR : UntRecs Mr md R) {x : WalRec}
    (hx : x ∈ R) :
    x.typ = crcType ∨ x.typ = metadataType ∨ x.typ = snapshotType ∨ x.typ = entryType := by
  rcases untRecs_mem hR hx with h | h
  · rcases fresh_typ (C := walCodec) (Mr := Mr) md x h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **After an entry record, an untouched WAL's reader reads only entry records** (in `VsLoop`'s form: the
records handled `acc`, then `rd`). -/
theorem untRecs_after_ent {Mr : WalMarshal} {md : List w8} {R : List WalRec} (hR : UntRecs Mr md R)
    {acc rest : List WalRec} {rd : WalRec} (h : R = acc ++ [rd] ++ rest)
    (he : ∃ x ∈ acc, x.typ = entryType) : rd.typ = entryType := by
  obtain ⟨c, es, rfl⟩ := hR
  rw [List.append_assoc, List.singleton_append] at h
  rcases List.append_eq_append_iff.1 h.symm with ⟨a', h1, -⟩ | ⟨c', -, h2⟩
  · obtain ⟨x, hx, hxt⟩ := he
    have hxm : x ∈ recsOf walCodec Mr md [] := by rw [h1]; exact List.mem_append_left _ hx
    exfalso
    rcases fresh_typ (C := walCodec) (Mr := Mr) md x hxm with h | h | h <;> rw [h] at hxt <;>
      simp [crcType, metadataType, snapshotType, entryType] at hxt
  · exact chainRecs_pend_typ Mr c es rd (by rw [h2]; simp)

end pure

end WalFs
end EtcdGrove
end Perennial

end
