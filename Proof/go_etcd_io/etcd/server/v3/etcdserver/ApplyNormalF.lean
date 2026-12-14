/- Lean-first (no Rocq counterpart). I-L.

**`applyEntryNormal.specOn` restricted to some entries** (zeldovich-4's applyNormal lead, 2026-12-13): `specOnF links prs F`
is `specOn links prs`'s triple for the calls with `F v3 m.data` only (the same text, one more premise). It lets a proof
at a link that does not yet cover every arm (the installed writer, `writerLink`/`srvPr`) state the arms it covers, and
the pieces combine (`specOnF_or`) into `specOn` (`specOn_of_specOnF`). Defs tier: a definition and pure lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ModeSpecs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section variants
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-L) **`specOn` at the calls whose `v3` and entry data meet `F`** (the module docstring). -/
def EtcdServer.applyEntryNormal.specOnF
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (F : Bool → List w8 → Prop) : Prop :=
  ∀ (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames)
    (b : GoInterface) (e : Loc) (m : EntryModel) (st : ApplyState) (v3 : Bool) (x : apply.ApplyKV)
    (γr : ReadNames) (k0 : Nat) (ot : Option GName) (v : w64) (A : List EntryModel) (γa : auth.AuthNames)
    (sa : auth.AuthState) (A₀ : List EntryModel) (r : apply.RestM) (rt : w64),
  E.authMode = .on γa → rt ≠ W64 0 → srvBeTie E b → F v3 m.data →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ ciRaftTerm γ.ci rt ∗
      (if v3 then iprop(
        isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) ∗ entryWaitOk ρ E m ∗
        entryRegd ρ.wait ρ.ids m ot ∗ entryAt e m ∗ applyThread γ st ∗ applyBackend γ ci b ∗
        srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVOn s E ρ.wait γ ρ.lw x sa ∗ srvWT E ∗ srvFS s ∗
        ⧗ 1 ∗ apply.adminWTs E ∗ srvAppliedOwn γr v ∗ appliedLogAt γr v x.log ∗ committedAtLeast γr m.index ∗
        kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗ srvRestM E γr k0 A ∗
        ⌜srvMemCover γr.raft γr.kv.c0 k0 A⌝ ∗ srvRLogLb γr.raft (A ++ [m]) ∗
        ⌜uint.Z v = uint.Z γr.raft.ai0 + A.length ∧ uint.Z γr.kv.c0 < uint.Z m.index⌝ ∗
        ⌜uint.Z m.index = uint.Z v + 1⌝ ∗
        ⌜st.pending = false ∧ entryOkOn E.lm x m ∧ m.typ = W32 0 ∧ receiptBound GF ≤ 2 ^ 48⌝ ∗
        (ciApplying ci m.index m.term ∗
          ⌜m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          ⌜uint.Z (ciEff γ st.k) + 1 = uint.Z m.index ∧ 1 ≤ uint.Z (ciEff γ st.k)⌝) ∗
        -- (C1's A1, 2026-10-28) the rights to issue tokens at the consistent index
        srvTokRights E (ciEff γ st.k))
      else iprop(
        isServerM s γ ci TM E ρ γr (Lk := links γr k0 ρ.lw) (PrW := prs γr k0 γ.ph.ls) ∗ entryWaitOk ρ E m ∗ entryAt e m ∗ applyThread γ st ∗
        applyBackend γ ci b ∗ srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvApplyKVOn s E ρ.wait γ ρ.lw x sa ∗
        srvWT E ∗ srvFS s ∗ ⧗ 1 ∗ apply.adminWTs E ∗ committedAtLeast γr m.index ∗ srvRestRpM E γr A₀ r ∗
        srvRLogLb γr.raft A₀ ∗ ⌜m ∈ A₀⌝ ∗
        ⌜st.pending = false ∧ entryOkOn E.lm x m ∧ m.typ = W32 0 ∧
          uint.Z m.index ≤ uint.Z (ciEff γ st.k) ∧ receiptBound GF ≤ 2 ^ 48 ∧ x.chain = γr.kv.ch0 ∧
          ∀ k, k ∈ γr.raft.raft.cfg → (r.mem !! k).isSome = true⌝)) }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"applyEntryNormal"))
      (Val #e)) (Val #v3))
  {{ RET #(); applyBackend γ ci b ∗ ciRaftTerm γ.ci rt ∗ srvLgReader s ∗ srvGoResLp s ρ.kv E ∗ mvcc.api.mvccReaders E.γ 1 ∗ srvFS s ∗
      (if v3 then iprop(
        (∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (sa' : auth.AuthState),
          srvApplyKVOn s E ρ.wait γ ρ.lw x' sa' ∗ ⌜entryStep (srvClaimM γr A) m true x x' out⌝ ∗
          entryDelivered ρ.wait m ot out ∗ srvAppliedPre γr v m.index x'.log ∗
          kvAppliedOn γr.raft γr.kv (A ++ [m]) x' sa' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m])) ∗
        (ciApplying ci m.index m.term ∗
          ∃ eff : w64, applyThread γ ⟨m.index, m.index, eff, false⟩) ∗
        srvTokRights E m.index)
      else iprop(
        (∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), srvApplyKVOn s E ρ.wait γ ρ.lw x' sa ∗
          ⌜entryStep (W64 0) m false x x' out⌝) ∗
        srvRestRpM E γr A₀ (restEntryV2 m r) ∗ applyThread γ st)) }}

/-- (I-L) The calls of two filters are the calls of their disjunction. -/
theorem EtcdServer.applyEntryNormal.specOnF_or
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (F G : Bool → List w8 → Prop)
    (hF : EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs F)
    (hG' : EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs G) :
    EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs (fun v3 d => F v3 d ∨ G v3 d) := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt hfg
  rcases hfg with h | h
  · exact hF s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt h
  · exact hG' s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt h

/-- (I-L) **`specOn` from a filter every call meets.** -/
theorem EtcdServer.applyEntryNormal.specOn_of_specOnF
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (F : Bool → List w8 → Prop) (hall : ∀ v3 d, F v3 d)
    (h : EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs F) :
    EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) links prs := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt
  exact h s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt (hall v3 m.data)

/-- (I-L) **`specOnF` from `specOn`**, at any filter. -/
theorem EtcdServer.applyEntryNormal.specOnF_of_specOn
    (links : ReadNames → Nat → GName → TLink GF) (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    (F : Bool → List w8 → Prop)
    (h : EtcdServer.applyEntryNormal.specOn (GF := GF) (hG := hG) links prs) :
    EtcdServer.applyEntryNormal.specOnF (GF := GF) (hG := hG) links prs F := by
  intro s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt _
  exact h s γ ci TM E ρ b e m st v3 x γr k0 ot v A γa sa A₀ r rt hM hrt hbt

end variants

end EtcdGrove
end Perennial
