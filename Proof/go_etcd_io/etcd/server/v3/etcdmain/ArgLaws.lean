/-
**The settings of `etcdmain`'s command line** (real start-up, 2026-12-24; Lean-first, no Rocq counterpart):
`etcdmain.MainArg_set`, what `FlagSet.Parse` asks of a setting `a`: its flag is registered, and that flag's value's `Set`
of the setting's text takes the flags' state `s` to `a.apply s`. Generated from the list of flags, then kept by hand.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Bindings
public import Proof.go_etcd_io.etcd.server.v3.etcdmain.GateNames
public import Proof.flag.ValueLaws
public import Proof.go_etcd_io.etcd.pkg.v3.flags.ValueLaws
public import Proof.go_etcd_io.etcd.pkg.v3.featuregate.FlagValue

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

namespace etcdmain

/-- The features set are among the server's. -/
def gatesKnown [GooseExts] (s : MainSt) : Prop := ∀ k, (s.gates !! k).isSome → (serverGateKnown !! k).isSome

theorem gatesKnown_apply [GooseExts] {s : MainSt} (h : gatesKnown s) (a : MainArg) (ha : a.ok) : gatesKnown (a.apply s) := by
  cases a
  case featureGates x M => exact featuregate.setGates_keys ha.2.2.1 h
  all_goals exact h

theorem gatesKnown_args [GooseExts] (args : List MainArg) {s : MainSt} (h : gatesKnown s) (ha : ∀ a ∈ args, a.ok) :
    gatesKnown (applyArgs s args) := by
  induction args generalizing s with
  | nil => exact h
  | cons a args ih =>
    exact ih (gatesKnown_apply h a (ha a List.mem_cons_self)) fun b hb => ha b (List.mem_cons_of_mem _ hb)

/-- So there are few. -/
theorem gatesKnown_fit [GooseExts] {s : MainSt} (h : gatesKnown s) : GMap.size s.gates ≤ 2 ^ 62 :=
  Nat.le_trans (featuregate.size_le_of_keys s.gates gateNames fun k hk => gateKnown_keys k (h k hk)) (by decide)

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]

/-- `Set` over a part of what its owner holds. -/
theorem valueSet_mono (v : GoInterface) (s : GoString) {P A A' Q : IProp GF} (h : P ⊢ A ∗ (A' -∗ Q)) :
    flag.valueSet v s A A' ⊢ flag.valueSet v s P Q := by
  unfold flag.valueSet
  iintro ⟨%ii, %hii, #H⟩
  iexists ii
  isplitr
  · ipureintro; exact hii
  iintro !> %Φ HP HΦ
  icases h $$ HP with ⟨HA, HQ⟩
  iapply H $$ HA
  inext
  iintro HA
  iapply HΦ
  iapply HQ $$ HA

/-- A field of the configuration, set. -/
theorem ownMainSt_cfg (p gate : Loc) (l : embed.FlagLocs) (m : MainLocs) (s : MainSt)
    (c' : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config) (A A' : IProp GF)
    (h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ A ∗ (A' -∗ (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ c'))) :
    ownMainSt p gate l m s ⊢ A ∗ (A' -∗ ownMainSt p gate l m { s with cfg := c' }) := by
  unfold ownMainSt named
  iintro ⟨Hec, Hr⟩
  icases h $$ Hec with ⟨HA, HQ⟩
  iframe HA
  iintro HA
  iframe Hr
  iapply HQ $$ HA

/-- One plain URL replaces what the flag held. -/
theorem urlsSt_set (s0 s : GoString) (st' : flags.URLsSt) (hs : types.plainPeerURL s)
    (h : flags.urlsSet (embed.urlsSt s0) s st') : st' = embed.urlsSt s := by
  have h0 : s ≠ [] := by
    rintro rfl
    have h1 := hs.1
    exact absurd h1 (by decide)
  have e : embed.urlsSt s = { texts := [s], urls := [netutil.peerURLOf s], allowed := [go!""] } := by
    unfold embed.urlsSt; rw [if_neg h0]
  have ha : (embed.urlsSt s0).allowed = [go!""] := by unfold embed.urlsSt; split <;> rfl
  unfold flags.urlsSet at h
  split at h
  · next hm =>
    rw [h]
    unfold embed.urlsSt at hm
    split at hm
    · simp at hm
    · simp only [List.mem_singleton] at hm; rw [hm]
  · rw [ha, if_neg (by simpa using h0)] at h
    obtain ⟨u, hu, rfl⟩ := h
    rw [e, netutil.parsedPeerURL_unique s _ _ hu (netutil.peerURLOf_parsed s hs)]

theorem MainArg_set
    (wp_BoolSet : flag.boolValue.Set.spec (GF := GF) (hG := hG))
    (wp_StringSet : flag.stringValue.Set.spec (GF := GF) (hG := hG))
    (wp_UintSet : flag.uintValue.Set.spec (GF := GF) (hG := hG))
    (wp_Uint64Set : flag.uint64Value.Set.spec (GF := GF) (hG := hG))
    (wp_Int64Set : flag.int64Value.Set.spec (GF := GF) (hG := hG))
    (wp_DurationSet : flag.durationValue.Set.spec (GF := GF) (hG := hG))
    (wp_URLsSet : flags.UniqueURLs.Set.spec (GF := GF) (hG := hG))
    (wp_SelSet : flags.SelectiveStringValue.Set.spec (GF := GF) (hG := hG))
    (wp_GateSet : featuregate.featureGate.Set.spec (GF := GF) (hG := hG))
    (p : Loc) (r : embed.CfgRefs) (l : embed.FlagLocs) (m : MainLocs) (s : MainSt) (hs : gatesKnown s) (a : MainArg) (ha : a.ok) :
    isPkgInit (PROP := IProp GF) pkg_id.flag ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.featuregate ∗ featuregate.gateEnv r.gate ⊢
    ∃ v, ⌜(a.name, v) ∈ mainBindings p r l m⌝ ∗
      flag.valueSet v a.text (ownMainSt p r.gate l m s) (ownMainSt p r.gate l m (a.apply s)) := by
  iintro ⟨#Hflag, #Hflags, #Hfg, #Henv⟩
  cases a with
  | memberName x =>
    iexists (flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Name" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 7) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Name" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.Name' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Name" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with Name' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.stringValue_set wp_StringSet _ _ x $$ Hflag
  | dataDir x =>
    iexists (flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Dir" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 0) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Dir" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.Dir' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"Dir" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with Dir' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.stringValue_set wp_StringSet _ _ x $$ Hflag
  | walDir x =>
    iexists (flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WalDir" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 1) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WalDir" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.WalDir' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"WalDir" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with WalDir' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.stringValue_set wp_StringSet _ _ x $$ Hflag
  | initialCluster x =>
    iexists (flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialCluster" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 43) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialCluster" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.InitialCluster' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialCluster" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with InitialCluster' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.stringValue_set wp_StringSet _ _ x $$ Hflag
  | token x =>
    iexists (flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialClusterToken" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 44) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialClusterToken" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.InitialClusterToken' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"InitialClusterToken" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with InitialClusterToken' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.stringValue_set wp_StringSet _ _ x $$ Hflag
  | logLevel x =>
    iexists (flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"LogLevel" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 75) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"LogLevel" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.LogLevel' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"LogLevel" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with LogLevel' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.stringValue_set wp_StringSet _ _ x $$ Hflag
  | compactionMode x =>
    iexists (flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionMode" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 80) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionMode" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.AutoCompactionMode' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionMode" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with AutoCompactionMode' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.stringValue_set wp_StringSet _ _ x $$ Hflag
  | compactionRetention x =>
    iexists (flag.ptrValue _root_.Perennial.flag.stringValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionRetention" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 79) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionRetention" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.AutoCompactionRetention' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"AutoCompactionRetention" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with AutoCompactionRetention' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.stringValue_set wp_StringSet _ _ x $$ Hflag
  | snapshotCount x =>
    iexists (flag.ptrValue _root_.Perennial.flag.uint64Value.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCount" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 8) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCount" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.SnapshotCount' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCount" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with SnapshotCount' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.uint64Value_set wp_Uint64Set _ _ x $$ Hflag
  | catchUp x =>
    iexists (flag.ptrValue _root_.Perennial.flag.uint64Value.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCatchUpEntries" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 103) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCatchUpEntries" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.SnapshotCatchUpEntries' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"SnapshotCatchUpEntries" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with SnapshotCatchUpEntries' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.uint64Value_set wp_Uint64Set _ _ x $$ Hflag
  | quota x =>
    iexists (flag.ptrValue _root_.Perennial.flag.int64Value.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"QuotaBackendBytes" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 12) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"QuotaBackendBytes" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.QuotaBackendBytes' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"QuotaBackendBytes" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with QuotaBackendBytes' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.int64Value_set wp_Int64Set _ _ x ha $$ Hflag
  | maxWals x =>
    iexists (flag.ptrValue _root_.Perennial.flag.uintValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxWalFiles" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 6) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxWalFiles" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.MaxWalFiles' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"MaxWalFiles" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with MaxWalFiles' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.uintValue_set wp_UintSet _ _ x $$ Hflag
  | corruptCheck x =>
    iexists (flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CorruptCheckTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 92) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CorruptCheckTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.CorruptCheckTime' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CorruptCheckTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with CorruptCheckTime' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.durationValue_set wp_DurationSet _ _ x ha $$ Hflag
  | downgradeCheck x =>
    iexists (flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DowngradeCheckTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 97) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DowngradeCheckTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.DowngradeCheckTime' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"DowngradeCheckTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with DowngradeCheckTime' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.durationValue_set wp_DurationSet _ _ x ha $$ Hflag
  | compactHashCheck x =>
    iexists (flag.ptrValue _root_.Perennial.flag.durationValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CompactHashCheckTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 93) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CompactHashCheckTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.CompactHashCheckTime' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"CompactHashCheckTime" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with CompactHashCheckTime' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.durationValue_set wp_DurationSet _ _ x ha $$ Hflag
  | gateway x =>
    iexists (flag.ptrValue _root_.Perennial.flag.boolValue.ty (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnableGRPCGateway" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)))
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 91) rfl
    have h : (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ s.cfg : IProp GF) ⊢ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnableGRPCGateway" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ s.cfg.EnableGRPCGateway' : IProp GF) ∗ (((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config go!"EnableGRPCGateway" (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p)) ↦ x : IProp GF) -∗
        (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p ↦ ({ s.cfg with EnableGRPCGateway' := x } : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config))) := Access.access
    dsimp only [MainArg.text, MainArg.apply]
    iapply valueSet_mono _ _ (ownMainSt_cfg p r.gate l m s _ _ _ h)
    iapply flag.boolValue_set wp_BoolSet _ _ x _ (by cases x <;> rfl) $$ Hflag
  | listenPeer x =>
    iexists (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.listenPeer)
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 2) rfl
    rw [show MainArg.text _ = x from rfl]
    iapply valueSet_mono (Q := ownMainSt p r.gate l m (MainArg.apply s (.listenPeer x))) _ _ ?_
    rotate_left
    · iapply flags.UniqueURLs_set wp_URLsSet l.listenPeer (embed.urlsSt s.vals.listenPeer) x (.inr (.inr ha)) $$ Hflags
    · unfold ownMainSt embed.ownFlagVals named
      iintro ⟨Hec, ⟨H1, H2, H3, H4, H5, H6, Hr⟩, Hcl, Hg⟩
      iframe H1
      iintro ⟨%st', %hst, H⟩
      rw [urlsSt_set _ _ _ ha hst]
      simp only [MainArg.apply]
      iframe
  | advertisePeer x =>
    iexists (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.advertisePeer)
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 26) rfl
    rw [show MainArg.text _ = x from rfl]
    iapply valueSet_mono (Q := ownMainSt p r.gate l m (MainArg.apply s (.advertisePeer x))) _ _ ?_
    rotate_left
    · iapply flags.UniqueURLs_set wp_URLsSet l.advertisePeer (embed.urlsSt s.vals.advertisePeer) x (.inr (.inr ha)) $$ Hflags
    · unfold ownMainSt embed.ownFlagVals named
      iintro ⟨Hec, ⟨H1, H2, H3, H4, H5, H6, Hr⟩, Hcl, Hg⟩
      iframe H5
      iintro ⟨%st', %hst, H⟩
      rw [urlsSt_set _ _ _ ha hst]
      simp only [MainArg.apply]
      iframe
  | listenClient x =>
    iexists (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.listenClient)
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 3) rfl
    rw [show MainArg.text _ = x from rfl]
    iapply valueSet_mono (Q := ownMainSt p r.gate l m (MainArg.apply s (.listenClient x))) _ _ ?_
    rotate_left
    · iapply flags.UniqueURLs_set wp_URLsSet l.listenClient (embed.urlsSt s.vals.listenClient) x (.inr (.inr ha)) $$ Hflags
    · unfold ownMainSt embed.ownFlagVals named
      iintro ⟨Hec, ⟨H1, H2, H3, H4, H5, H6, Hr⟩, Hcl, Hg⟩
      iframe H2
      iintro ⟨%st', %hst, H⟩
      rw [urlsSt_set _ _ _ ha hst]
      simp only [MainArg.apply]
      iframe
  | advertiseClient x =>
    iexists (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.advertiseClient)
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 27) rfl
    rw [show MainArg.text _ = x from rfl]
    iapply valueSet_mono (Q := ownMainSt p r.gate l m (MainArg.apply s (.advertiseClient x))) _ _ ?_
    rotate_left
    · iapply flags.UniqueURLs_set wp_URLsSet l.advertiseClient (embed.urlsSt s.vals.advertiseClient) x (.inr (.inr ha)) $$ Hflags
    · unfold ownMainSt embed.ownFlagVals named
      iintro ⟨Hec, ⟨H1, H2, H3, H4, H5, H6, Hr⟩, Hcl, Hg⟩
      iframe H6
      iintro ⟨%st', %hst, H⟩
      rw [urlsSt_set _ _ _ ha hst]
      simp only [MainArg.apply]
      iframe
  | listenMetrics x =>
    iexists (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty l.listenMetrics)
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 5) rfl
    rw [show MainArg.text _ = x from rfl]
    iapply valueSet_mono (Q := ownMainSt p r.gate l m (MainArg.apply s (.listenMetrics x))) _ _ ?_
    rotate_left
    · iapply flags.UniqueURLs_set wp_URLsSet l.listenMetrics (embed.urlsSt s.vals.listenMetrics) x (.inr (.inr ha)) $$ Hflags
    · unfold ownMainSt embed.ownFlagVals named
      iintro ⟨Hec, ⟨H1, H2, H3, H4, H5, H6, Hr⟩, Hcl, Hg⟩
      iframe H4
      iintro ⟨%st', %hst, H⟩
      rw [urlsSt_set _ _ _ ha hst]
      simp only [MainArg.apply]
      iframe
  | clusterState x =>
    iexists (flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SelectiveStringValue.ty m.clusterState)
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 109) rfl
    rw [show MainArg.text _ = x from rfl]
    iapply valueSet_mono (Q := ownMainSt p r.gate l m (MainArg.apply s (.clusterState x))) _ _ ?_
    rotate_left
    · iapply flags.SelectiveStringValue_set wp_SelSet m.clusterState [go!"new", go!"existing"] s.cluster x (by simpa [MainArg.ok] using ha) $$ Hflags
    · unfold ownMainSt named
      iintro ⟨Hec, Hvals, Hcl, Hg⟩
      iframe Hcl
      iintro H
      simp only [MainArg.apply]
      iframe
  | featureGates x M =>
    iexists (featuregate.flagValue r.gate)
    isplitr
    · ipureintro; exact List.mem_of_getElem? (i := 106) rfl
    rw [show MainArg.text _ = x from rfl]
    iapply valueSet_mono (Q := ownMainSt p r.gate l m (MainArg.apply s (.featureGates x M))) _ _ ?_
    rotate_left
    · iapply featuregate.flagValue_set wp_GateSet r.gate x true serverGateKnown s.gates M ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
        (gatesKnown_fit (gatesKnown_apply hs (.featureGates x M) ha))
      iframe Hfg Henv
    · unfold ownMainSt named
      iintro ⟨Hec, Hvals, Hcl, Hg⟩
      iframe Hg
      iintro H
      simp only [MainArg.apply]
      iframe

end laws

end etcdmain

end EtcdGrove
end Perennial
