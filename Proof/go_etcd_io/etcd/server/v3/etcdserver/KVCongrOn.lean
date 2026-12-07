/-
**The auth-on KV vocabulary under congruent KV names** (#84 part 2, AO0's name lemmas, 2026-12-05;
`notes/p2-AO.md`, "(b) The auth-on `Put` entry"): a member's KV names agree with the dist view's only
up to `kvCongr` (they differ in the member's own `cok`, `hi`, `hist`, slots and prefix), so an auth-on
entry stated at the view's names (`Γ.kv`) meets the member's spec (at `ρ.kv`) through these:

- `kvAu1G_kvCongr`: a client's update told `G` reads only the state's variable `st`;
- `grantedAt_kvCongr`, `kvFold_kvCongr` (and `kvModel`/`kvAuth`/`kvLeases`/`admStates`): the models of the
  committed log read only the start values `c0`, `ch0`, `log0`;
- `writeGrantG_kvCongr`: the grant reads those, the lease mode `lm` and the auth history's name `hist`,
  which `kvCongr` leaves out (a member's own until the auth history is the cluster's): the lemma takes
  its equality besides.

Additive: new lemmas only, about the definitions of `InvRequest`, `KVAuthModel` and `ProposeOn`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ProposeOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- The KV fold of a log reads only the start values (`c0`, `ch0`, `log0`), which `kvCongr` keeps. -/
theorem kvFold_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (L : List EntryModel) :
    kvFold γk L = kvFold γk' L := by
  rw [kvFold_congr γk γk' h.2.1 h.2.2.1 h.2.2.2.1]

theorem kvModel_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (L : List EntryModel) :
    kvModel γk L = kvModel γk' L := by
  simp only [kvModel, kvFold_kvCongr h L]

theorem kvAuth_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (L : List EntryModel) :
    kvAuth γk L = kvAuth γk' L := by
  simp only [kvAuth, kvFold_kvCongr h L]

theorem kvLeases_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (L : List EntryModel) :
    kvLeases γk L = kvLeases γk' L := by
  simp only [kvLeases, kvFold_kvCongr h L]

theorem admStates_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (L : List EntryModel) :
    admStates γk L = admStates γk' L := by
  obtain ⟨-, hc, hch, hl, -⟩ := h
  simp only [admStates, hc, hch, hl]

/-- A grant at the committed log `L` is one at congruent names. -/
theorem grantedAt_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (rq : apply.IRRModel)
    (L : List EntryModel) : grantedAt γk rq L ↔ grantedAt γk' rq L := by
  rw [grantedAt_iff, grantedAt_iff, kvAuth_kvCongr h, kvModel_kvCongr h]

/-- `grantedAt_kvCongr` as an equality of the predicates (to rewrite under binders). -/
theorem grantedAt_kvCongr_eq {γk γk' : KVNames} (h : kvCongr γk γk') :
    grantedAt γk = grantedAt γk' := by
  funext rq L
  exact propext (grantedAt_kvCongr h rq L)

end pure

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- A client's KV update is the same at names with the same state variable (`kvCongr`'s first
conjunct). -/
theorem kvAu1G_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (f : KVState → KVState)
    (G Q : KVState → IProp GF) : kvAu1G (GF := GF) γk f G Q = kvAu1G γk' f G Q := by
  obtain ⟨hst, -⟩ := h
  simp only [kvAu1G, etcdKV, hst]

/-- A lower bound of the auth history is the same at names with the same history name. -/
theorem authHistLb_hist {γk γk' : KVNames} (hh : γk.hist = γk'.hist) (hs : List auth.AuthState) :
    authHistLb (GF := GF) γk hs = authHistLb γk' hs := by
  simp only [authHistLb, hh]

/-- **A write's grant at congruent names with the same auth history** (`kvCongr` keeps the start
values and the lease mode; `hist` is a member's own name, so its equality is a hypothesis). -/
theorem writeGrantG_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (hh : γk.hist = γk'.hist)
    (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel) (L₀ : List EntryModel)
    (σ : KVState) : writeGrantG (GF := GF) γk Gb rq₀ L₀ σ = writeGrantG γk' Gb rq₀ L₀ σ := by
  have hlm : γk.lm = γk'.lm := h.2.2.2.2.2.2.2.2.1
  have hrl : γk.rlog = γk'.rlog := h.2.2.2.2.2.2.1
  unfold writeGrantG
  simp only [admStates_kvCongr h, authHistLb_hist hh, kvModel_kvCongr h, kvLeases_kvCongr h,
    grantedAt_kvCongr_eq h, hlm, hrl]

/-- A client's update told a write's grant, at congruent names with the same auth history: the
update and the grant moved together (what an auth-on entry at the view's names needs of a member's
`opGrantT`). -/
theorem kvAu1G_writeGrantG_kvCongr {γk γk' : KVNames} (h : kvCongr γk γk') (hh : γk.hist = γk'.hist)
    (f : KVState → KVState) (Gb : apply.HeaderModel → IProp GF) (rq₀ : apply.IRRModel)
    (L₀ : List EntryModel) (Q : KVState → IProp GF) :
    kvAu1G (GF := GF) γk f (writeGrantG γk Gb rq₀ L₀) Q =
      kvAu1G γk' f (writeGrantG γk' Gb rq₀ L₀) Q := by
  rw [kvAu1G_kvCongr h]
  congr 1
  funext σ
  exact writeGrantG_kvCongr h hh Gb rq₀ L₀ σ

end defsHF

end EtcdGrove
end Perennial
