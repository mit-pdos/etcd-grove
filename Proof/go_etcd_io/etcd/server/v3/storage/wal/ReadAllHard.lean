/-
**`ReadAll` at a hard stop** (F12 (D1), `WAL.ReadAll.spec`'s `hard`, coordinator-E #84 7589433193): what the
reader of the files `ReadAll` decodes does when the registered layout's tail is a hard stop (`TailHard`, the
handle's `HardHandle`, from the `walDecStopI` witness at registration, `walTailsRes_hardIf`): it reads only records
of known types (no `Type`-0 record: the last file's reader from `wr` meets none, `HardRd`'s `¬ TornAt`, so the
`Y` of `walReadFiles_running_end` is empty), and it stops neither at the end nor at a stop `errors.Is` takes for
`io.ErrUnexpectedEOF` (the last file's stop, `HardRd`). So `ReadAll`'s loop does not end at `io.EOF`: its
success arm is excluded.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.ReadAllEnd
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Inv
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedSoft

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section hard
variable [GooseExts]

/-- **The files' reader at a hard-stop layout** (see the file header). -/
theorem readAll_hard {C : WalCodec} (hC : C.Ok) {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (hab : WalAbsD C Mr d lay ents) (hex : TailExact lay)
    (hwr : lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length) (kk : Nat) (hkk : kk < lay.segs.length)
    (hT : TailHard C Mr d lay) (hH : HardHandle C Mr d lay) :
    (∀ y ∈ (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).recs, WalTypKnown y.typ) ∧
    (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).stop ≠ .eof ∧
    (walDecodeFiles C ((lay.segs.drop kk).map segImg) 0#32).stop.unexpectedEOF = false := by
  obtain ⟨es, -, Y, hY0, hrec, -, -, -, -, hlast⟩ := walReadFiles_running_end hC hab hex hwr kk hkk
  obtain ⟨g, hg⟩ : ∃ g, lay.segs.getLast? = some g := by
    cases h : lay.segs.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hab.nonempty
    | some g => exact ⟨g, rfl⟩
  have hHg := hH g hg
  rw [hT.1, ← hwr] at hHg
  obtain ⟨hlr, hls⟩ := hlast g hg
  obtain ⟨hnT, hne, hnu⟩ := hHg
  have hY : Y = [] := by
    cases Y with
    | nil => rfl
    | cons y Y' =>
      exact absurd ⟨y, by rw [show List.map (fun x => x.fst) g.bs = segImg g from rfl, hlr]; simp, hY0 y rfl⟩ hnT
  subst hY
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [hrec, List.append_nil] at hy
    apply segsPend_typ Mr d.metadata (segsOf (histM d) lay.cuts)
      (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) es
    rcases List.mem_append.1 hy with h | h
    · exact List.mem_append_left _ (List.mem_of_mem_drop h)
    · exact List.mem_append_right _ h
  · rw [← hls]; exact hne
  · rw [← hls]; exact hnu

end hard

end WalFs
end EtcdGrove
end Perennial
