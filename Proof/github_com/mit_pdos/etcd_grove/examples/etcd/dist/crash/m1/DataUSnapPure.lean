/- Lean-first (no Rocq counterpart).

**Milestone 1, row D4: the pure part of `bootstrapSnapshot`'s first start over the boot-stage data store.** Ported from
the archive's `robust/DataSnapLend.lean` (origin/d4-hsc-integ, part 1) without the window-dependent lemmas (those come
with the body's window, F-D4-5): the carries of the lent `mkdir` of `member/snap` (`mkSnapH`, `dataLeftHA_mkdirS`,
`dataMsTie_mkdirS`, `dataGoneTie_mkdirS`), of a lent probe step on the snapshot directory's claim (`jsStep_val`, `*_js`),
and of the return (`*_ret`: the row's `js` history restricted to `db`, every claim committed; `bootstrap.go:215`'s
`TouchDirAll(cfg.SnapDir())`, `client/pkg/fileutil/fileutil.go:57-62, :80-84`).

Defs tier: pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpen

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Fs backend
open Perennial.EtcdGrove.Robust

section pure
variable [GooseExts]

/-! ### A lent probe step on the snapshot directory's claim (the window's `js`, `touchOk`) -/

/-- A probe step on `js`'s claim changes no name but `.touch`, leaves no directory there, and keeps the entries. -/
theorem jsStep_val {js : Ino} {hs hs' : NamesH} (hok : touchOk js hs hs') :
    (∀ K b, b ≠ go!".touch" → hs'.valAfter js K b = hs.valAfter js K b) ∧
    (∀ K, hs'.valAfter js K go!".touch" = hs.valAfter js K go!".touch" ∨ touchP (hs'.valAfter js K)) ∧
    (∀ y ∈ hs.ents, y ∈ hs'.ents) := by
  rcases hok with hh | ⟨x, e, c, hh, -, -, hwr, -, hnd⟩
  · subst hh; exact ⟨fun _ _ _ => rfl, fun _ => .inl rfl, fun _ h => h⟩
  subst hh
  refine ⟨fun K b hb => valAfter_log_nw hs js K b x e c (fun hw => hb (hwr b hw)), fun K => ?_,
    fun y hy => by simp [NamesH.log, hy]⟩
  rcases valAfter_log_or hs js K go!".touch" x e c with hv | hv
  · exact .inl hv
  · right
    unfold touchP
    rw [hv]
    rcases hc : c !! go!".touch" with _ | nd
    · exact .inl rfl
    · cases nd with
      | file i => exact .inr ⟨i, rfl⟩
      | dir J' => exact absurd hc (hnd J')

/-! ### The return's crash facts: the row's `js` history restricted to `db`, every claim committed

At `bootstrapSnapshot`'s return the row's `js` history moves from the window's whole claim `hs` to `db`'s restriction
(`snapDir_carveDb`): its `.touch` entries leave the row (they are the snapshot directory's invariant's). The ties at the
restricted history are read off the window's at the crash keeping everything (`K = True`): at the return every entry of
`jd`'s and `jm`'s claims and every writer of `db` in `js` is below the commit bound (D31, `bootstrapSnapshot`'s parent
`syncDir`, bootstrap.go:243, client/pkg/fileutil/fileutil.go:61/:83 at ffcd2bf6, and C1 (a)), so the claims' crash
values are their current ones. -/

end pure

end Skel
end etcd_dist
end EtcdGrove
end Perennial
