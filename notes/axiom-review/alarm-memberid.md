# A listed alarm's `MemberID` at the client (`pbAlarmResponseT_reg`, #102 item 16)

**Status: approved by coordinator-E (#102 8040986344) once the Go test is in; it is `examples/axiomcx/alarmmember`.** The author's note, 2026-12-24.

**The change.** `maintAlarmRecv` (`Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/MaintMsg.lean`), what a client receives of an `AlarmResponse`:

```lean
-- old: of each alarm
q.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ a.alarm
-- new
q.[etcdserverpb.AlarmMember, go!"MemberID"] ↦□ a.memberID ∗ q.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ a.alarm
```

It is the `recv` of `pbAlarmResponseT`, which the axiom `pbAlarmResponseT_reg` registers for `etcdserverpb.AlarmResponse`: the axiom's text is
unchanged and it **claims more**. No other axiom reaches `maintAlarmRecv` (dependency graph of `tcb-report`, 2c5b315c105 against e609b602832).

**Why.** `maintenance.AlarmDisarm(ctx, am)` reads `am.MemberID` and `am.Alarm` (`client/v3/maintenance.go:161-166`); `RunQuota` passes it the
alarm listed.

**In Lean.** `pbAlarmResponseT_repSat` is proved with the new field: `alarmMemTree`, the store of the decoded message, already had `MemberID` at the wire
content's value.

**In Go.** `examples/axiomcx/alarmmember` (etcd at the pin `683d2a83b`, `-race`, five runs, no failure and no race reported):

| Test | What it shows |
|---|---|
| `TestDecode` | 100 alarms of distinct ids (0 and 2^64-1 among them) from a real grpc server over TCP: every `MemberID` and `Alarm` as sent, in order |
| `TestThreeAlarms` | a real cluster of three members with an alarm of each: the ids are the members' own (`Status`) |
| `TestMemberID` | one member raises `NOSPACE` at its quota: every member lists its id, not zero; `AlarmDisarm` at another member's id leaves the alarm, at the listed id clears it |

In the first two, several goroutines read each reply while other calls run on the connection: nothing writes a reply after the call returned. In
`TestThreeAlarms` one alarm is raised by the member at its quota; the test sends the `ACTIVATE` requests for the other two. The fault runs of the quota
workload do not show this by themselves: `AlarmDisarm` with both fields zero disarms every alarm.
