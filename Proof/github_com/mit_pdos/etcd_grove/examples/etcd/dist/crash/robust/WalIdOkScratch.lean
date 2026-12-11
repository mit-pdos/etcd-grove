/- Lean-first (no Rocq counterpart).

**SCRATCH (M5 (iv), 2026-12-11; not for landing): `walIdOk`, the WAL metadata's member id as a pure fact on the WAL
store's abstract state.** Go: the first start's `wal.Create` writes the metadata `Metadata{NodeID: id, ClusterID: cid}`
(`server/etcdserver/bootstrap.go:712-715`, `walMetaEnc (bootGo.id cfg U) cid`, `BootFirstComp.lean:641`); nothing
rewrites it (`Save`, the drop record and catch-up's growth append records, a crash keeps a prefix of them); a restart
reads it back (`wal.ReadAll`'s metadata, `bootstrap.go` `readWAL`). The hard steps of the proposal, checked here:
* the fact on each abstract step: `none` (trivial), `Create` (`walIdOk_create`), the drop (`walIdOk_drop`), growth and the
  first `Save`/sync (`walIdOk_grow`: same `md`), a crash (`walIdOk_crash`);
* `walMetaEnc` is injective (`walMetaEnc_inj`, from protowire's varint read back, `WalMetaBytes.lean`);
* the tie at the restart: the closed state's `md = walMetaEnc ic.1 ic.2` (`walClosedK`) and `walIdOk id w` give
  `ic.1 = id` (`walIdOk_ic`);
* the store's lifecycle half with the fact beside it (`compWalLifeI`) keeps the two stability properties the restart
  needs (`compWalLifeI_dropStable`, `compWalLifeI_growStable`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootRestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalMetaBytes

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode
open Perennial.EtcdGrove.Robust

section pure
variable [GooseExts]

/-- **The WAL's metadata names the member `id`** (see the file header). -/
def walIdOk (id : w64) : WalAbs → Prop
  | .made md _ _ => ∃ cid, md = walMetaEnc id cid
  | .none => True

theorem walIdOk_none (id : w64) : walIdOk id .none := trivial

theorem walIdOk_create (id cid : w64) (H : List StorContents) (m : Nat) :
    walIdOk id (.made (walMetaEnc id cid) H m) := ⟨cid, rfl⟩

theorem walIdOk_grow {id : w64} {md : WalMeta} {H H' : List StorContents} {m m' : Nat}
    (h : walIdOk id (.made md H m)) : walIdOk id (.made md H' m') := h

theorem walIdOk_drop {id : w64} (Hs : WalHist) {w : WalAbs} (h : walIdOk id w) : walIdOk id (walAbsDrop Hs w) := by
  cases w with
  | none => trivial
  | made md H m => exact h

theorem walIdOk_crash {id : w64} {w w' : WalAbs} (hc : walAbsCrash w w') (h : walIdOk id w) : walIdOk id w' := by
  cases w with
  | none => simp only [walAbsCrash] at hc; subst hc; trivial
  | made md H m =>
    obtain ⟨j, -, -, rfl⟩ := hc
    exact h

/-- **`walMetaEnc` is injective** (the bytes are `0x08`, `id`'s varint, `0x10`, `cid`'s; a varint reads back). -/
theorem walMetaEnc_inj {a b c d : w64} (h : walMetaEnc a b = walMetaEnc c d) : a = c ∧ b = d := by
  rw [walMetaEnc_bytes, walMetaEnc_bytes] at h
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append, List.cons.injEq,
    true_and] at h
  have h1 := congrArg Wire.readVarint h
  rw [walMeta_readVal, walMeta_readVal] at h1
  simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, true_and] at h1
  obtain ⟨hac, hrest⟩ := h1
  have h2 := congrArg Wire.readVarint hrest
  rw [← List.append_nil (varintEnc (uint.nat b)), ← List.append_nil (varintEnc (uint.nat d)),
    walMeta_readVal, walMeta_readVal] at h2
  simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h2
  exact ⟨by apply BitVec.eq_of_toNat_eq; exact hac, by apply BitVec.eq_of_toNat_eq; exact h2⟩

/-- **The restart's tie**: a closed WAL's metadata `walMetaEnc ic.1 ic.2` (`walClosedK`) under `walIdOk id` names `id`. -/
theorem walIdOk_ic {id : w64} {md : WalMeta} {H : List StorContents} {m : Nat} {ic : w64 × w64}
    (h : walIdOk id (.made md H m)) (hmd : md = walMetaEnc ic.1 ic.2) : ic.1 = id := by
  obtain ⟨cid, hc⟩ := h
  rw [hmd] at hc
  exact (walMetaEnc_inj hc).1

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The store's lifecycle half with the member's id** (the proposal's `compWalLife id`): `walIdOk id w` beside
`compWalLife`. -/
def compWalLifeI (id : w64) (γwf γbn γpn γwt : GName) (w : WalAbs) : IProp GF :=
  iprop(⌜walIdOk id w⌝ ∗ compWalLife γwf γbn γpn γwt w)

theorem compWalLifeI_dropStable (id : w64) (γwf γbn γpn γwt : GName) :
    walDropStable (compWalLifeI (GF := GF) id γwf γbn γpn γwt) := by
  intro Hs w
  unfold compWalLifeI
  iintro ⟨%h, Hl⟩
  isplitr
  · ipureintro; exact walIdOk_drop Hs h
  iapply compWalLife_dropStable γwf γbn γpn γwt Hs w $$ Hl

theorem compWalLifeI_growStable (id : w64) (γwf γbn γpn γwt : GName) :
    walGrowStable (compWalLifeI (GF := GF) id γwf γbn γpn γwt) := by
  intro md H m H' m' hb hpre hm
  unfold compWalLifeI
  iintro ⟨%h, Hl⟩
  isplitr
  · ipureintro; exact walIdOk_grow h
  iapply compWalLife_growStable γwf γbn γpn γwt md H m H' m' hb hpre hm $$ Hl

end defs

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
