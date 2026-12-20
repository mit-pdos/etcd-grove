package dist

import (
	"bytes"
	"fmt"
	"math/rand/v2"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"
	"time"
	"unsafe"

	"golang.org/x/sys/unix"

	"github.com/mit-pdos/etcd-grove/examples/etcd/dist/deployment"
	"github.com/mit-pdos/etcd-grove/examples/lib/robust"
)

// The crash points TestDefragCrash aims at, each an event of the member's snap directory (inotify)
// that a defragmentation makes, in its order (storage/backend's defragBlocking, defragNonBlocking and
// finishDefrag): the member is killed as soon as the test sees the event, then its files synced or
// its disk's power lost, as robust's crashes.
var defragPoints = []struct {
	name string
	mask uint32
	what string
}{
	{"create", unix.IN_CREATE, "db.tmp.* created (createDefragTmpDB): the copy about to start"},
	{"copy", unix.IN_MODIFY, "db.tmp.* written (defragdb, defragdbAndTrackLastKeys, catchUpDefrag): the copy under way"},
	{"closed", unix.IN_CLOSE_WRITE, "db.tmp.* synced and closed (finishDefrag): just before the rename"},
	{"renamed", unix.IN_MOVED_TO, "db.tmp.* renamed over db (finishDefrag): before or at the directory's sync"},
	{"reopened", unix.IN_OPEN, "db opened again after the rename (finishDefrag): after the directory's sync"},
}

// snapDir is the member's snap directory, where its backend's db and the defragmentation's db.tmp.*
// are (its data directory is its restartable's data subdirectory: Start).
func snapDir(mb *robust.Restartable) string {
	return filepath.Join(mb.Dir, "data", "member", "snap")
}

// awaitDefragPoint watches dir until the crash point p's event (with name db.tmp.* or db, and for
// "reopened" after a rename over db), or until the deadline or stop; it reports whether it saw it.
func awaitDefragPoint(dir string, p int, deadline time.Time, stop <-chan struct{}) (bool, error) {
	fd, err := unix.InotifyInit1(unix.IN_NONBLOCK | unix.IN_CLOEXEC)
	if err != nil {
		return false, err
	}
	defer unix.Close(fd)
	for {
		if _, err := os.Stat(dir); err == nil {
			break
		}
		if time.Now().After(deadline) {
			return false, nil
		}
		time.Sleep(50 * time.Millisecond)
	}
	if _, err := unix.InotifyAddWatch(fd, dir, unix.IN_CREATE|unix.IN_MODIFY|unix.IN_CLOSE_WRITE|unix.IN_MOVED_TO|unix.IN_OPEN); err != nil {
		return false, err
	}
	renamed := false
	buf := make([]byte, 64*1024)
	for time.Now().Before(deadline) {
		select {
		case <-stop:
			return false, nil
		default:
		}
		pfd := []unix.PollFd{{Fd: int32(fd), Events: unix.POLLIN}}
		if _, err := unix.Poll(pfd, 100); err != nil && err != unix.EINTR {
			return false, err
		}
		n, err := unix.Read(fd, buf)
		if err == unix.EAGAIN || n <= 0 {
			continue
		}
		if err != nil {
			return false, err
		}
		for off := 0; off+unix.SizeofInotifyEvent <= n; {
			ev := (*unix.InotifyEvent)(unsafe.Pointer(&buf[off]))
			name := string(bytes.TrimRight(buf[off+unix.SizeofInotifyEvent:off+unix.SizeofInotifyEvent+int(ev.Len)], "\x00"))
			off += unix.SizeofInotifyEvent + int(ev.Len)
			tmp := strings.HasPrefix(name, "db.tmp")
			switch defragPoints[p].name {
			case "create", "copy", "closed":
				if tmp && ev.Mask&defragPoints[p].mask != 0 {
					return true, nil
				}
			case "renamed":
				if name == "db" && ev.Mask&unix.IN_MOVED_TO != 0 {
					return true, nil
				}
			case "reopened":
				if name == "db" && ev.Mask&unix.IN_MOVED_TO != 0 {
					renamed = true
				}
				if renamed && name == "db" && ev.Mask&unix.IN_OPEN != 0 {
					return true, nil
				}
			}
		}
	}
	return false, nil
}

// leftovers describes what a crash left in the snap directory: the db.tmp.* files and whether db is
// there.
func leftovers(dir string) string {
	es, err := os.ReadDir(dir)
	if err != nil {
		return "no snap directory"
	}
	var tmps []string
	db := false
	for _, e := range es {
		if strings.HasPrefix(e.Name(), "db.tmp") {
			tmps = append(tmps, e.Name())
		}
		db = db || e.Name() == "db"
	}
	return fmt.Sprintf("db %v, %d db.tmp.*", db, len(tmps))
}

// awaitServing waits until the member at endpoint ep serves clients (server.MainLogger serves them
// only once the member is ready), from the machine m, within d.
func awaitServing(m *robust.Machine, ep string, d time.Duration) bool {
	deadline := time.Now().Add(d)
	for time.Now().Before(deadline) {
		if conn, err := m.Dial(ep, time.Second); err == nil {
			conn.Close()
			return true
		}
		time.Sleep(100 * time.Millisecond)
	}
	return false
}

// maintNote reads a checked maint workload's result line (client.RunMaint's note): its counts.
func maintNote(l string) (defrags, compared, alarms int, ok bool) {
	const pfx = "maint: checked ("
	if !strings.HasPrefix(l, pfx) {
		return 0, 0, 0, false
	}
	if _, err := fmt.Sscanf(l[len(pfx):], "defrags %d, hashes compared %d, alarm lists %d", &defrags, &compared, &alarms); err != nil {
		return 0, 0, 0, false
	}
	return defrags, compared, alarms, true
}

// TestDefragCrash runs deployments with the maint workload, which defragments the members while
// the other workloads write and check, with etcd's corruption checks on (every member's restart runs
// the initial check), and crashes members at each step of a defragmentation (defragPoints, in turn;
// the member at random, so both the blocking and the non-blocking path, as each member's deployment
// field says), instead of at random times: killed, then its files synced or its disk's power lost
// (both, at random, where the device mapper is available), then restarted. It passes if no process
// panics and no member exits (a restart refusing what a defragmentation's crash left, or the initial
// corruption check failing, is a member's exit or panic), every workload's checks ran, the maint
// workload's checks were reached (defragmentations that returned, hashes compared, alarm lists read),
// every crash point was hit, and every member serves clients at the end. It runs only with DIST_RUN
// set; DEFRAG_ROUNDS deployments (default 2), DEFRAG_HITS crashes per point (default 3).
func TestDefragCrash(t *testing.T) {
	if os.Getenv("DIST_RUN") == "" {
		t.Skip("set DIST_RUN=1 to run (minutes per deployment; namespaces need root)")
	}
	if robust.RerunTest(t, "TestDefragCrash", "2h", testing.Short(), []string{"DIST_RUN=1",
		"DEFRAG_ROUNDS=" + os.Getenv("DEFRAG_ROUNDS"), "DEFRAG_HITS=" + os.Getenv("DEFRAG_HITS")}) {
		return
	}
	netns := robust.NetnsAvailable() == nil
	crash := robust.CrashKill
	if robust.PowerAvailable() == nil {
		crash = robust.CrashMixed
	}
	rounds, hits := 2, 3
	if r, err := strconv.Atoi(os.Getenv("DEFRAG_ROUNDS")); err == nil && r > 0 {
		rounds = r
	}
	if h, err := strconv.Atoi(os.Getenv("DEFRAG_HITS")); err == nil && h > 0 {
		hits = h
	}
	mixes := [][]Workload{
		{{Kind: deployment.KV, Clients: 4, Ops: 300}},
		{{Kind: deployment.Compact}, {Kind: deployment.PutGet}, {Kind: deployment.Durable, Clients: deployment.MaxDurable}},
	}
	for r := 1; r <= rounds && !t.Failed(); r++ {
		ws := append(append([]Workload(nil), mixes[(r-1)%len(mixes)]...),
			Workload{Kind: deployment.Maint, Clients: 3, Ops: 1500})
		defragCrashRound(t, r, netns, crash, ws, hits)
	}
}

// defragCrashRound runs one deployment of TestDefragCrash: the workloads ws, hits crashes per crash
// point (while the maint workload runs: its rounds are many, so that it outlasts them; the run's
// deadline bounds it).
func defragCrashRound(t *testing.T, round int, netns bool, crash string, ws []Workload, hits int) {
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	n, err := robust.NewNetworkOrLocal(netns, "df")
	if err != nil {
		t.Fatal(err)
	}
	defer n.Close()
	ms, addr, err := MemberMachines(n, 3, 20000+2*rand.IntN(5000))
	if err != nil {
		t.Fatal(err)
	}
	nms, nodes, err := NodeMachines(n, ws)
	if err != nil {
		t.Fatal(err)
	}
	d, err := RandomDeployment(fmt.Sprintf("f%d-%d", os.Getpid(), round), 3, addr, ws, nodes)
	if err != nil {
		t.Fatalf("%v: %v", d, err)
	}
	// The shared generator may leave the corruption checks off. Use the
	// original defrag test's enabled checks and distribution of periods.
	d.Cfg.CorruptCheckTime = pick(int64(20*time.Millisecond), int64(200*time.Millisecond), int64(2*time.Second))
	d.Cfg.CompactHashCheckTime = pick(int64(20*time.Millisecond), int64(200*time.Millisecond), int64(2*time.Second))
	d.Cfg.InitialCorruptCheck = true
	// both defragmentation paths in the cluster
	d.Members[0].BlockingDefrag, d.Members[1].BlockingDefrag = true, false
	if err := WellFormed(d); err != nil {
		t.Fatalf("%v: %v", d, err)
	}
	cfg := robust.Config{Crash: crash, Downtime: time.Second, Netns: netns, Deadline: 20 * time.Minute,
		SetupWait: 3 * time.Minute}
	work, err := os.MkdirTemp("", "etcddefrag-")
	if err != nil {
		t.Fatal(err)
	}
	start := time.Now()
	r, err := robust.NewRun(cfg, robust.Command{Path: exe, Env: []string{"DIST_PROC=1"}}, n, work)
	if err != nil {
		t.Fatal(err)
	}
	c, err := Start(d, r, n, ms, nms)
	if err != nil {
		r.Stop()
		t.Fatalf("%v: %v", d, err)
	}
	done := make(chan Result)
	stopAim := make(chan struct{})
	go func() { done <- c.Run() }()
	// the aimed crashes: every point hits times, in turn, at a random member each attempt
	type hit struct {
		point, member string
		blocking      bool
		power         bool
		left          string
	}
	var got []hit
	misses := 0
	aimDone := make(chan struct{})
	go func() {
		defer close(aimDone)
		for k := 0; k < hits*len(defragPoints); k++ {
			p := k % len(defragPoints)
			for {
				select {
				case <-stopAim:
					return
				default:
				}
				i := rand.IntN(len(c.members))
				mb := c.members[i]
				seen, err := awaitDefragPoint(snapDir(mb), p, time.Now().Add(20*time.Second), stopAim)
				if err != nil {
					t.Errorf("watching %s: %v", mb.Name, err)
					return
				}
				if !seen {
					misses++
					continue
				}
				h := hit{point: defragPoints[p].name, member: mb.Name, blocking: d.Members[i].BlockingDefrag}
				before := r.Stats.PowerLosses.Load()
				r.CrashThen(mb, func() {
					h.power = r.Stats.PowerLosses.Load() > before
					h.left = leftovers(snapDir(mb))
				})
				got = append(got, h)
				// the next crash once this member serves again (one member down at a time)
				awaitServing(c.clients[0], d.Members[i].Client, 3*time.Minute)
				break
			}
		}
	}()
	var res Result
	select {
	case res = <-done:
		close(stopAim)
		<-aimDone
	case <-aimDone:
		res = <-done
		close(stopAim)
	}
	// every member serves clients at the end
	for _, m := range d.Members {
		if !awaitServing(c.clients[0], m.Client, 3*time.Minute) {
			t.Errorf("round %d: member %s does not serve clients at the end", round, m.Name)
		}
	}
	r.Stop()
	c.Stop()
	byPoint := map[string]int{}
	var lines []string
	for _, h := range got {
		byPoint[h.point]++
		lines = append(lines, fmt.Sprintf("%s at %s (blocking %v): power loss %v, left %s", h.point, h.member, h.blocking, h.power, h.left))
	}
	sort.Strings(lines)
	t.Logf("round %d: %v (%v)\n  %s\n  %s\n  crashes (%d attempts missed):\n    %s", round, d, time.Since(start).Round(time.Second),
		&r.Stats, strings.Join(res.Lines, "\n  "), misses, strings.Join(lines, "\n    "))
	if res.Err != nil {
		t.Errorf("round %d: %v (work directory kept: %s)", round, res.Err, work)
		return
	}
	for _, pt := range defragPoints {
		if byPoint[pt.name] == 0 {
			t.Errorf("round %d: crash point %s (%s) never hit", round, pt.name, pt.what)
		}
	}
	if res.Checked() != len(d.Workloads) {
		t.Errorf("round %d: %d of %d workloads checked", round, res.Checked(), len(d.Workloads))
	}
	for _, l := range res.Lines {
		if defrags, compared, alarms, ok := maintNote(l); ok && (defrags == 0 || compared == 0 || alarms == 0) {
			t.Errorf("round %d: the maint workload's checks were not all reached: %q", round, l)
		}
	}
	if !t.Failed() {
		os.RemoveAll(work)
	}
}
