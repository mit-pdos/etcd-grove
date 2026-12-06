/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/lib/cluster3/StartCluster.lean` (W4 of
`notes/watch-cut-plan.md`, 2026-10-22; package `partition`'s `startCluster` until 2026-11-05, at
linkv3p's configuration, with the clients). Lean-first (no Rocq counterpart).

The three peer URL slices and the initial cluster's map (from the configuration's fields); the
ghost state of the cluster and its members (`etcdstart.alloc3`, in the cluster's compaction mode,
the peers in `bootstrap`'s order, a permutation of the ids, the client's `etcdKV` at the first
member's names), each member's pure boot facts kept (`memberBoot`'s: its names, what `memberAt`
records); `StartMember` for each member, the thread token passed along (`memberServed`'s
`srvGoRes`), its watch server kept; the servers' slice; `StartBridge` for each member's client
address (the bridge owned, its address serving what the member serves at its table, `memberRegs`; phase 7's switch, SW1) and the bridges' slice;
`clusterUp`. Every step's error ends with `ok = false`.

(lease-mono3's pass 2(a), 2026-11-06, `notes/lease-mono3-plan.md`; step 2, 2026-11-14: every mode,
until then not the revocable one, a scope premise) One proof for every lease mode: `alloc3` and
`StartMember` at the mode (in the revocable mode with the members' ids apart, `leaseIdsApart`),
each member's registrations kept whole (`servedRegs`, from `memberServed` to `memberAt`), and the
client's `etcdKV` (`alloc3`'s `if`) in the mode `none` only, as `clusterAt`'s `match`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.StartRes
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.StartCluster
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.StartMember
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.StartBridge
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc3
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.cluster3.Dir
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace cluster3

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open etcdstart (httpURL memberBoot)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.cluster3.Assumptions]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem StartCluster.wp_proof
    (wp_StartMember : StartMember.spec (GF := GF) (hG := hG))
    (wp_StartBridge : StartBridge.spec (GF := GF) (hG := hG))
    (hne : mvcc.api.names_nonempty.law)
    -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s spec at a boot conf change
    (wp_MarshalBoot : proto.MarshalBootConfChange.spec (GF := GF) (hG := hG)) :
    StartCluster.spec (GF := GF) (hG := hG) := by
  intro cfg N id₁ id₂ id₃ ps ctxs boot lg cmp lm Hcfg Hbf Htb HLv Hrb48 HrbN HwbN Hbuq Hrf
    Hdbo Hmux Hms Hrun Hap HlP
  -- (lease-mono3) the mode: `alloc3` at it, `StartMember` at it, `etcdKV` in the mode `none` only
  wp_start as ⟨#Hzlg, Hstart, Htok, #Hprem⟩
  ihave %Hlg := zapLoggerOk_ne_null lg $$ Hzlg
  -- the members' start bundles (to `alloc3`) and the bridges' listen rights (to `StartBridge`)
  icases startRes_members cfg $$ Hstart with ⟨⟨Hs₁, Hs₂, Hs₃⟩, Hba₁, Hba₂, Hba₃⟩
  iunfold premises at Hprem
  icases Hprem with ⟨#Hb₁, #Hb₂, #Hb₃⟩
  -- (premises to axioms, 2026-11-24: until then the premise `bootMarshal`) `proto.Marshal`'s bytes at the
  -- bootstrap log's conf changes, from its trust-boundary spec and the log's bytes (`Hbf.wire`)
  ihave #Hpp : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hmarsh := bootMarshal_of_spec wp_MarshalBoot _ _ _ Hbf.wire $$ Hpp
  -- `context`'s `closedchan`, from its package's facts
  ihave #Hcci : context.isClosedchanInit (GF := GF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  (try wp_auto)
  -- the peer URLs and the initial cluster's map, read-only from here on (D19r (F))
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %peer₁ ⟨Hpeer₁, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %peer₂ ⟨Hpeer₂, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %peer₃ ⟨Hpeer₃, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  wp_apply wp_map_make1 (K := GoString) (V := go_etcd_io.etcd.client.pkg.v3.types.URLs)
    as %pm Hpm
  wp_apply wp_mapInsert $$ Hpm as Hpm
  wp_apply wp_mapInsert $$ Hpm as Hpm
  wp_apply wp_mapInsert $$ Hpm as Hpm
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Hpeer₁ with #Hpeer₁
  imod ownSlice_persist _ _ _ $$ Hpeer₂ with #Hpeer₂
  imod ownSlice_persist _ _ _ $$ Hpeer₃ with #Hpeer₃
  imod ownMap_persist _ _ _ $$ Hpm with #Hpm
  -- the URLs in the forms `startMember` takes
  have hsl : ∀ p : Loc, slice.mk p (W64 (max (max (0 + 1) 0) 0)) (W64 (max (max (0 + 1) 0) 0)) =
      slice.mk p (W64 1) (W64 1) := fun _ => rfl
  simp only [hsl] at *
  ihave #Hq₁ : (slice.mk peer₁ (W64 1) (W64 1)) ↦*□ [httpURL cfg.Peer1'] $$ []
  · iExactEq Hpeer₁; rfl
  ihave #Hq₂ : (slice.mk peer₂ (W64 1) (W64 1)) ↦*□ [httpURL cfg.Peer2'] $$ []
  · iExactEq Hpeer₂; rfl
  ihave #Hq₃ : (slice.mk peer₃ (W64 1) (W64 1)) ↦*□ [httpURL cfg.Peer3'] $$ []
  · iExactEq Hpeer₃; rfl
  ihave #Hu₁ : (slice.mk peer₁ (W64 1) (W64 1)) ↦*□ initURLs3 cfg cfg.Name1' $$ []
  · iExactEq Hpeer₁; simp [initURLs3]; rfl
  ihave #Hu₂ : (slice.mk peer₂ (W64 1) (W64 1)) ↦*□ initURLs3 cfg cfg.Name2' $$ []
  · iExactEq Hpeer₂; simp [initURLs3, Ne.symm Hcfg.n12]; rfl
  ihave #Hu₃ : (slice.mk peer₃ (W64 1) (W64 1)) ↦*□ initURLs3 cfg cfg.Name3' $$ []
  · iExactEq Hpeer₃; simp [initURLs3, Ne.symm Hcfg.n13, Ne.symm Hcfg.n23]; rfl
  ihave #Hcm : pm ↦$□ GMap.insert cfg.Name3' (slice.mk peer₃ (W64 1) (W64 1))
      (GMap.insert cfg.Name2' (slice.mk peer₂ (W64 1) (W64 1))
        (GMap.insert cfg.Name1' (slice.mk peer₁ (W64 1) (W64 1)) ∅)) $$ []
  · iExactEq Hpm; rfl
  -- the ghost state of the cluster and its members (`etcdstart.alloc3`, the peers in `bootstrap`'s
  -- order; the client's `etcdKV` at the first member's names)
  -- (2026-10-24, rafthttp stage 6d) the directory well formed, its hosts the peer addresses
  have Hnz := etcdstart.id_nz id₁ id₂ id₃ Hbf.idLow Hbf.idLow0
  have Hdok : netDirOk (dir3 cfg id₁ id₂ id₃) :=
    dir3_ok cfg Hcfg id₁ id₂ id₃ (Hnz id₁ (by simp)) (Hnz id₂ (by simp)) (Hnz id₃ (by simp))
  have hblen0 : boot.length = 3 := by rw [Hbf.boot.1, Hbf.perm.length_eq]; rfl
  imod (etcdstart.alloc3W hne id₁ id₂ id₃ ps Hbf.perm ctxs boot Hbf.toBootCore (dir3 cfg id₁ id₂ id₃)
      cfg.Peer1' cfg.Peer2' cfg.Peer3' Hdok.1 (dir3_host cfg id₁ id₂ id₃) (by omega) (by omega)
      cfg.Name1' cfg.Name2' cfg.Name3' (some cfg.Client1') (some cfg.Client2') (some cfg.Client3') lm Hrun Hap
      cmp 0)
      $$ Hmarsh Hs₁ Hs₂ Hs₃
    with ⟨%γ, %reg₁, %reg₂, %reg₃, %ρ₁, %ρ₂, %ρ₃, %E₁, %E₂, %E₃, %Φs, %γn, ⟨#Hpin₁, #Hpin₂, #Hpin₃⟩, %Hal, Hmb₁, ⟨#Hsl₁, Hfr₁⟩, Hmb₂,
    ⟨#Hsl₂, Hfr₂⟩, Hmb₃, ⟨#Hsl₃, Hfr₃⟩, Hetcd⟩
  obtain ⟨hvs, hrule, hboot, hγn1, hγn2, hlog₁, -, -, -, -, -, -, hst₂, hst₃, hcmp₁, hcret₁⟩ := Hal
  obtain ⟨hn12, hn13, hn23⟩ := etcdstart.id_ne id₁ id₂ id₃ Hbf.idLow Hbf.idLow0
  have hblen : (LogEntry.toEntries boot 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen0]
  -- the three members, each served
  iunfold memberBoot at Hmb₁
  icases Hmb₁ with ⟨%Hp₁, Hmb₁⟩
  ihave Hmb₁ : memberBoot { γ with reg := reg₁ } ctxs ρ₁ E₁ Φs id₁ cmp lm $$ [Hmb₁]
  · iunfold memberBoot; iframe; ipureintro; exact Hp₁
  wp_apply (wp_StartMember cfg N cfg.Name1' cfg.Peer1' cfg.Client1' (slice.mk peer₁ (W64 1) (W64 1)) pm lg
      (slice.mk peer₁ (W64 1) (W64 1)) (slice.mk peer₂ (W64 1) (W64 1))
      (slice.mk peer₃ (W64 1) (W64 1)) ps
      (LogEntry.toEntries boot 0) ctxs (dir3 cfg id₁ id₂ id₃) id₁ { γ with reg := reg₁ } ρ₁ E₁ Φs γn cmp lm
      Hcfg Htb HLv Hrb48 HrbN HwbN hvs hrule hboot hblen hγn1 hγn2
      Hdok (by simp [dir3])
      (dir3_dirsOk cfg id₁ id₂ id₃ ps Hbf.perm) Hcfg.len1 Hcfg.fp1 Hcfg.fc1 Hbuq Hrf Hdbo Hmux Hms HlP) $$ [Hfr₁ Htok Hmb₁] as %s₁ %err₁ Hr₁
  · iframe; iframe #
  icases Hr₁ with (⟨%Herr, Htok⟩ | ⟨%Herr, Hup₁⟩)
  · cases err₁ with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; ipureintro; rfl
  subst Herr
  wp_auto
  iunfold memberServed at Hup₁
  icases Hup₁ with ⟨%E₁', %γw₁, %cid₁, %mid₁, %HE₁, #Hreq₁, #Hrd₁, Hgo₁, Hctl₁, #Hsr₁,
    ⟨%pw₁, %R₁, #Hws₁, %HR₁, #Hwl₁, #Hstr₁, #Htb₁⟩, %Hnr₁⟩
  iunfold srvGoRes at Hgo₁
  icases Hgo₁ with ⟨-, Htok⟩
  iunfold memberBoot at Hmb₂
  icases Hmb₂ with ⟨%Hp₂, Hmb₂⟩
  ihave Hmb₂ : memberBoot { γ with reg := reg₂ } ctxs ρ₂ E₂ Φs id₂ cmp lm $$ [Hmb₂]
  · iunfold memberBoot; iframe; ipureintro; exact Hp₂
  wp_apply (wp_StartMember cfg N cfg.Name2' cfg.Peer2' cfg.Client2' (slice.mk peer₂ (W64 1) (W64 1)) pm lg
      (slice.mk peer₁ (W64 1) (W64 1)) (slice.mk peer₂ (W64 1) (W64 1))
      (slice.mk peer₃ (W64 1) (W64 1)) ps
      (LogEntry.toEntries boot 0) ctxs (dir3 cfg id₁ id₂ id₃) id₂ { γ with reg := reg₂ } ρ₂ E₂ Φs γn cmp lm
      Hcfg Htb HLv Hrb48 HrbN HwbN hvs hrule hboot hblen hγn1 hγn2
      Hdok (by simp [dir3, Ne.symm hn12])
      (dir3_dirsOk cfg id₁ id₂ id₃ ps Hbf.perm) Hcfg.len2 Hcfg.fp2 Hcfg.fc2 Hbuq Hrf Hdbo Hmux Hms HlP)
    $$ [Hfr₂ Htok Hmb₂] as %s₂ %err₂ Hr₂
  · iframe; iframe #
  icases Hr₂ with (⟨%Herr, Htok⟩ | ⟨%Herr, Hup₂⟩)
  · cases err₂ with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; ipureintro; rfl
  subst Herr
  wp_auto
  iunfold memberServed at Hup₂
  icases Hup₂ with ⟨%E₂', %γw₂, %cid₂, %mid₂, %HE₂, #Hreq₂, #Hrd₂, Hgo₂, Hctl₂, #Hsr₂,
    ⟨%pw₂, %R₂, #Hws₂, %HR₂, #Hwl₂, #Hstr₂, #Htb₂⟩, %Hnr₂⟩
  iunfold srvGoRes at Hgo₂
  icases Hgo₂ with ⟨-, Htok⟩
  iunfold memberBoot at Hmb₃
  icases Hmb₃ with ⟨%Hp₃, Hmb₃⟩
  ihave Hmb₃ : memberBoot { γ with reg := reg₃ } ctxs ρ₃ E₃ Φs id₃ cmp lm $$ [Hmb₃]
  · iunfold memberBoot; iframe; ipureintro; exact Hp₃
  wp_apply (wp_StartMember cfg N cfg.Name3' cfg.Peer3' cfg.Client3' (slice.mk peer₃ (W64 1) (W64 1)) pm lg
      (slice.mk peer₁ (W64 1) (W64 1)) (slice.mk peer₂ (W64 1) (W64 1))
      (slice.mk peer₃ (W64 1) (W64 1)) ps
      (LogEntry.toEntries boot 0) ctxs (dir3 cfg id₁ id₂ id₃) id₃ { γ with reg := reg₃ } ρ₃ E₃ Φs γn cmp lm
      Hcfg Htb HLv Hrb48 HrbN HwbN hvs hrule hboot hblen hγn1 hγn2
      Hdok (by simp [dir3, Ne.symm hn13, Ne.symm hn23])
      (dir3_dirsOk cfg id₁ id₂ id₃ ps Hbf.perm) Hcfg.len3 Hcfg.fp3 Hcfg.fc3 Hbuq Hrf Hdbo Hmux Hms HlP)
    $$ [Hfr₃ Htok Hmb₃] as %s₃ %err₃ Hr₃
  · iframe; iframe #
  icases Hr₃ with (⟨%Herr, Htok⟩ | ⟨%Herr, Hup₃⟩)
  · cases err₃ with
    | nil => exact absurd rfl Herr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; ipureintro; rfl
  subst Herr
  wp_auto
  iunfold memberServed at Hup₃
  icases Hup₃ with ⟨%E₃', %γw₃, %cid₃, %mid₃, %HE₃, #Hreq₃, #Hrd₃, Hgo₃, Hctl₃, #Hsr₃,
    ⟨%pw₃, %R₃, #Hws₃, %HR₃, #Hwl₃, #Hstr₃, #Htb₃⟩, %Hnr₃⟩
  iunfold srvGoRes at Hgo₃
  icases Hgo₃ with ⟨-, Htok⟩
  iclear Hb₁ Hb₂ Hb₃ Hq₁ Hq₂ Hq₃ Hu₁ Hu₂ Hu₃ Hcm Hpeer₁ Hpeer₂ Hpeer₃ Hpm
  -- `srvs := []*etcdserver.EtcdServer{s1, s2, s3}`
  wp_apply wp_slice_literal (V := Loc) (l := [s₁, s₂, s₃])
  try (isplitr; (ipureintro; rfl))
  iintro %srvsp ⟨Hsrvs, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  (try wp_auto)
  imod ownSlice_persist _ _ _ $$ Hsrvs with #Hsrvs
  -- the three bridges, each to its member's client address
  wp_apply (wp_StartBridge cfg.Bridge1' cfg.Client1'
      (fun a => memberRegs lm a s₁ E₁' ρ₁ cid₁ mid₁ R₁)) $$ [Hba₁]
    as %br₁ %berr₁ Hbr₁
  · iframe; iframe #
  icases Hbr₁ with (⟨%Hberr, Hob₁, #Hbr₁, %Hfw₁⟩ | %Hberr)
  rotate_left
  · cases berr₁ with
    | nil => exact absurd rfl Hberr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; ipureintro; rfl
  subst Hberr
  wp_auto
  wp_apply (wp_StartBridge cfg.Bridge2' cfg.Client2'
      (fun a => memberRegs lm a s₂ E₂' ρ₂ cid₂ mid₂ R₂)) $$ [Hba₂]
    as %br₂ %berr₂ Hbr₂
  · iframe; iframe #
  icases Hbr₂ with (⟨%Hberr, Hob₂, #Hbr₂, %Hfw₂⟩ | %Hberr)
  rotate_left
  · cases berr₂ with
    | nil => exact absurd rfl Hberr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; ipureintro; rfl
  subst Hberr
  wp_auto
  wp_apply (wp_StartBridge cfg.Bridge3' cfg.Client3'
      (fun a => memberRegs lm a s₃ E₃' ρ₃ cid₃ mid₃ R₃)) $$ [Hba₃]
    as %br₃ %berr₃ Hbr₃
  · iframe; iframe #
  icases Hbr₃ with (⟨%Hberr, Hob₃, #Hbr₃, %Hfw₃⟩ | %Hberr)
  rotate_left
  · cases berr₃ with
    | nil => exact absurd rfl Hberr
    | ok ei => ?_
    wp_auto
    iapply HΦ; ileft; ipureintro; rfl
  subst Hberr
  wp_auto
  -- `brs := []bridge.Bridge{br1, br2, br3}`
  wp_apply wp_slice_literal (V := GoInterface) (l := [br₁, br₂, br₃])
  try (isplitr; (ipureintro; rfl))
  iintro %brsp ⟨Hbrs, -⟩
  simp only [go.arrayLiteralSize, List.foldl]
  imod ownSlice_persist _ _ _ $$ Hbrs with #Hbrs
  (try wp_auto)
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iframe Htok
  iunfold clusterUp
  iexists γ, γn, ρ₁, ρ₂, ρ₃, E₁', E₂', E₃', cid₁, cid₂, cid₃, mid₁, mid₂, mid₃, R₁, R₂, R₃,
    s₁, s₂, s₃, br₁, br₂, br₃
  iunfold clusterAt
  iframe Hob₁ Hob₂ Hob₃ Hctl₁ Hctl₂ Hctl₃
  -- (M2, the storage side, N1) each member's server in the cluster's mode: its stand-in's,
  -- through `envAgree`
  have off₁ : E₁'.cmp = cmp := HE₁.1.2.2.2.trans Hp₁.2.2.2.2.2.2.1
  have off₂ : E₂'.cmp = cmp := HE₂.1.2.2.2.trans Hp₂.2.2.2.2.2.2.1
  have off₃ : E₃'.cmp = cmp := HE₃.1.2.2.2.trans Hp₃.2.2.2.2.2.2.1
  obtain ⟨hr₁, hc₁, hch₁, hl₁, -⟩ := Hp₁
  obtain ⟨hr₂, hc₂, hch₂, hl₂, -⟩ := Hp₂
  obtain ⟨hr₃, hc₃, hch₃, hl₃, -⟩ := Hp₃
  iframe #
  isplitr
  · iunfold memberAt
    iframe #
    isplitr
    · ipureintro; exact Hfw₁ Hnr₁
    isplitr
    · ipureintro; exact Hnr₁
    isplitr
    · ipureintro; exact HR₁
    ipureintro; exact ⟨⟨reg₁, hr₁⟩, hc₁, hch₁, hl₁, off₁⟩
  isplitr
  · iunfold memberAt
    iframe #
    isplitr
    · ipureintro; exact Hfw₂ Hnr₂
    isplitr
    · ipureintro; exact Hnr₂
    isplitr
    · ipureintro; exact HR₂
    ipureintro; exact ⟨⟨reg₂, hr₂⟩, hc₂, hch₂, hl₂, off₂⟩
  isplitr
  · iunfold memberAt
    iframe #
    isplitr
    · ipureintro; exact Hfw₃ Hnr₃
    isplitr
    · ipureintro; exact Hnr₃
    isplitr
    · ipureintro; exact HR₃
    ipureintro; exact ⟨⟨reg₃, hr₃⟩, hc₃, hch₃, hl₃, off₃⟩
  -- (lease-mono3) the client's `etcdKV` in the mode `none` only
  cases lm with
  | none =>
    dsimp only
    isimp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at Hetcd
    iframe Hetcd
    ipureintro; exact ⟨hst₂, hst₃, hcmp₁, hcret₁⟩
  | mono | revocable =>
    dsimp only
    isplitl []; · itrivial
    ipureintro; exact ⟨hst₂, hst₃, hcmp₁, hcret₁⟩

end proof

end cluster3
end EtcdGrove
end Perennial
