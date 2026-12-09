/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M1's WAL component, decision (c) of 2026-12-09: the WAL history lent to raft; branch
`robust-scaffold-rndur/2026-12-09`, not for landing).** The crash of a born WAL (`WalAbs.made md (c :: H) m`) whose
history `walHistH` raft's durable invariant (`rnDurInvK`) owns for the whole run: the store's born arm only lends it,
and gets it back at a crash through `rnDurK_crash.law`'s callback, which returns a prefix `Hs.take j` (`n ≤ j ≤ |Hs|`,
`n` the synced mark) of the history raft held then. The next generation's abstract state is recomputed from that
prefix (`walAbsOfHist`, `WalReads.lean`), not taken from the store's ghost state.

So far, the bridge to `walHistAbs`: `walReadsOf_eq` (a `walHistAbs` abstract history is `walReadsOf`'s) and
`walHistAbs_readsOf` (every prefix reads).

Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStore

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- **Every prefix reads**: then the history describes `walReadsOf` (`walHistAbs`). -/
theorem walHistAbs_readsOf {Hs : WalHist}
    (hr : ∀ j, 1 ≤ j → j ≤ Hs.length → (walRead (Hs.take j)).isSome) : walHistAbs Hs (walReadsOf Hs) := by
  refine ⟨walReadsOf_length Hs, ?_⟩
  intro j h1 h2
  rw [walReadsOf_getElem?, ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Nat.sub_add_cancel h1]
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp (hr j h1 h2)
  rw [hσ]; rfl

/-- **A `walHistAbs` abstract history is `walReadsOf`'s**: so the store's born arm at `made md H m` with history `Hs`
is `walAbsOfHist md Hs m`. -/
theorem walReadsOf_eq {Hs : WalHist} {H : List StorContents} (h : walHistAbs Hs H) : walReadsOf Hs = H := by
  apply List.ext_getElem?
  intro i
  rw [walReadsOf_getElem?]
  split
  · rename_i hi
    have := h.2 (i + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at this
    have hH : i < H.length := by rw [h.1]; exact hi
    rw [this, List.getElem?_eq_getElem hH]
    rfl
  · rename_i hi
    rw [List.getElem?_eq_none (by rw [h.1]; omega)]

end pure

end Robust
end EtcdGrove
end Perennial
