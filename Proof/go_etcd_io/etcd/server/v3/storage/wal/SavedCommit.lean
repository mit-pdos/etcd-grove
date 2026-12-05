/- Lean-first (no Rocq counterpart).

# A saved history's commit covers the bootstrap log (B4-S2, `notes/etcd-crash-b4-s2.md`)

The pure half of B4's "`bootLen ≤ σ.commit` for saved histories" (`notes/etcd-crash-b4.md` §3.3): if every
state record a WAL history holds has a commit at least `b` (`walSavesBoot b`: every `Save` of a non-empty hard
state), and the history holds one (`walHasState`), then the history's last saved hard state (`walLastHS`), hence
every read of it (`walReadAllOk`, `walRead`), has a commit at least `b`. At `b = bootLen` this is the restart's
`bootLen ≤ σ.commit` on a WAL past its first durable `Save`.

`walSavesBoot bootLen` of the server's histories is not proved here: it is a fact of the hard states the server
saves (raft's in-memory commit after `StartNode`'s bootstrap, or after a restart at a commit at least `bootLen`),
which today's raft model states only for traced clusters (`ownLogGhost_boot`); see the S2 note.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllWFPure
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open WalEnc go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **Every state record of `H` has a commit at least `b`**: each `Save` of a non-empty hard state (the
`Save`s that write a state record, `saveState`). -/
def walSavesBoot (b : Nat) (H : WalHist) : Prop :=
  ∀ (h : HardStateM) (es : List EntryM), WalOpG.save h es ∈ H → ¬ hsEmptyP h → b ≤ uint.nat h.Commit'

/-- **`H` holds a state record**: a `Save` of a non-empty hard state. -/
def walHasState (H : WalHist) : Prop :=
  ∃ (h : HardStateM) (es : List EntryM), WalOpG.save h es ∈ H ∧ ¬ hsEmptyP h

theorem walSavesBoot_foldl (b : Nat) : ∀ (H : WalHist) (p : HardStateM), walSavesBoot b H →
    (b ≤ uint.nat p.Commit' ∨ walHasState H) →
    b ≤ uint.nat (H.foldl (fun p o => match o with
      | .save h _ => phsNext p h | .snap _ _ => p | .drop _ => p) p).Commit'
  | [], p, _, hp => by
    rcases hp with hp | ⟨_, _, hm, _⟩
    · exact hp
    · cases hm
  | o :: H, p, hs, hp => by
    have hsH : walSavesBoot b H := fun h es hm he => hs h es (List.mem_cons_of_mem _ hm) he
    have hcons : walHasState (o :: H) → (∀ h es, o = WalOpG.save h es → hsEmptyP h) → walHasState H := by
      rintro ⟨h, es, hm, he⟩ ho
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd (ho h es rfl) he
      · exact ⟨h, es, hm, he⟩
    rw [List.foldl_cons]
    apply walSavesBoot_foldl b H _ hsH
    cases o with
    | save h es =>
      by_cases he : hsEmptyP h
      · have e : phsNext p h = p := phsNext_empty p h he
        simp only [e]
        exact hp.imp id (fun hh => hcons hh (fun h' es' ho => by cases ho; exact he))
      · have e : phsNext p h = h := phsNext_ne p h he
        simp only [e]
        exact Or.inl (hs h es (List.mem_cons_self ..) he)
    | snap m al =>
      exact hp.imp id (fun hh => hcons hh (fun _ _ ho => by cases ho))
    | drop hd =>
      exact hp.imp id (fun hh => hcons hh (fun _ _ ho => by cases ho))

/-- **The last saved hard state of a history holding a state record has a commit at least `b`**, when every
state record has. -/
theorem walLastHS_savesBoot {b : Nat} {H : WalHist} (hs : walSavesBoot b H) (hh : walHasState H) :
    b ≤ uint.nat (walLastHS H).Commit' :=
  walSavesBoot_foldl b H hsZero hs (Or.inr hh)

/-- **`ReadAll`'s read of such a history has a commit at least `b`** (`walReadAllOk_hs`). -/
theorem walReadAllOk_savesBoot {b : Nat} {I : WalHist} {cut : Nat} {s : w64 × w64} {σ : StorContents}
    (h : walReadAllOk I cut s σ) (hs : walSavesBoot b I) (hh : walHasState I) : b ≤ σ.commit := by
  unfold StorContents.commit
  rw [walReadAllOk_hs h]
  exact walLastHS_savesBoot hs hh

/-- **A blank history holds no state record** (`walBlank`'s `Save`s are of the empty hard state): the two
cases of B4's crash split (`notes/etcd-crash-b4.md` §3.3) are exclusive. -/
theorem walBlank_not_hasState {H : WalHist} (hb : walBlank H) : ¬ walHasState H := by
  rintro ⟨h, es, hm, he⟩
  exact he (hb _ hm).2

end pure

end WalFs
end EtcdGrove
end Perennial

end
