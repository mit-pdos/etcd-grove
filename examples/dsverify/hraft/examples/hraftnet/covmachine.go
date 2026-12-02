//go:build covmachine

package hraftnet

import "time"

// WarmOrch is Orch(d) with the admin running alone for ms first and ops operations per client: the
// coverage runs' orchestrator (covmachine; examples/dsverify/hraftrobust). Not in the driver's build
// (tag covmachine): in the theorem, any schedule and any number Orch draws are allowed, so neither
// adds anything to it.
func WarmOrch(d Deployment, ms uint64, ops uint64) {
	if !WellFormed(d) {
		return
	}
	configure(d, chooseN0(uint64(len(d.Servers))))
	Register()
	go admin(d)
	time.Sleep(time.Duration(ms) * time.Millisecond)
	remoteCheck(d, ops)
}
