// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//go:build linux && !cluster_proxy

package e2e

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"
	"unsafe"

	"github.com/stretchr/testify/require"
	"google.golang.org/grpc"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/e2e"
)

// TestSnapshotManyConcurrentSlowDisk sends many Snapshot requests to a member whose database
// is not in the page cache and whose disk is slow, and checks that the member survives.
//
// It needs root and the device mapper's delay target (the dm-delay module) to make a slow disk,
// and is skipped without them.
func TestSnapshotManyConcurrentSlowDisk(t *testing.T) {
	const (
		requests    = 12000 // more than the 10,000 threads Go allows a process
		connections = 12
		readDelayMS = 5000
	)
	disk := newDelayedDisk(t)
	e2e.BeforeTest(t)
	ctx := t.Context()

	epc, err := e2e.NewEtcdProcessCluster(ctx, t,
		e2e.WithClusterSize(1),
		e2e.WithKeepDataDir(true),
		e2e.WithDataDirPath(disk.dir),
	)
	require.NoError(t, err)
	defer epc.Close()
	defer disk.setReadDelay(t, 0)
	member := epc.Procs[0].(*e2e.EtcdServerProcess)

	var clients []*clientv3.Client
	for i := 0; i < connections; i++ {
		c, cerr := clientv3.New(clientv3.Config{
			Endpoints:   member.EndpointsGRPC(),
			DialTimeout: 5 * time.Second,
			DialOptions: []grpc.DialOption{grpc.WithNoProxy()},
		})
		require.NoError(t, cerr)
		defer c.Close()
		clients = append(clients, c)
	}

	value := strings.Repeat("x", 1<<20)
	for i := 0; i < 64; i++ {
		_, err = clients[0].Put(ctx, fmt.Sprintf("key%d", i), value)
		require.NoError(t, err)
	}
	time.Sleep(time.Second) // let the backend commit

	// What memory pressure does: page the database out. Then read what every request reads
	// first (the storage version), so that the requests wait for the disk in the copy only.
	db := filepath.Join(member.Config().DataDirPath, "member", "snap", "db")
	pageOut(t, etcdPID(t, member.Config().DataDirPath), db)
	_, err = clients[0].Status(ctx, member.EndpointsGRPC()[0])
	require.NoError(t, err)

	disk.setReadDelay(t, readDelayMS)
	rctx, cancel := context.WithTimeout(ctx, 40*time.Second)
	defer cancel()
	var wg sync.WaitGroup
	for i := 0; i < requests; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			rc, serr := clients[i%connections].Snapshot(rctx)
			if serr != nil {
				return
			}
			defer rc.Close()
			// The member may refuse the request; it must not exit.
			_, _ = rc.Read(make([]byte, 1024))
		}()
	}
	wg.Wait()
	disk.setReadDelay(t, 0)

	logs := member.Logs() // IsRunning forgets a process that exited
	require.Truef(t, member.IsRunning(), "the member exited; its last output:\n%s", fatalLines(logs.Lines()))
	gctx, gcancel := context.WithTimeout(ctx, 30*time.Second)
	defer gcancel()
	_, err = clients[0].Get(gctx, "key0")
	require.NoError(t, err)
}

func fatalLines(lines []string) string {
	for i, l := range lines {
		if strings.Contains(l, "thread limit") || strings.HasPrefix(l, "fatal error") || strings.HasPrefix(l, "panic") {
			return strings.Join(lines[i:min(i+3, len(lines))], "")
		}
	}
	return strings.Join(lines[max(0, len(lines)-3):], "")
}

// delayedDisk is an ext4 file system on a loop device under a dm-delay device.
type delayedDisk struct {
	dir, name, loop, sectors string
}

func newDelayedDisk(t *testing.T) *delayedDisk {
	if testing.Short() {
		t.Skip("skipping in short mode")
	}
	if os.Geteuid() != 0 {
		t.Skip("needs root to set up a slow disk")
	}
	for _, tool := range []string{"losetup", "blockdev", "dmsetup", "mkfs.ext4", "mount", "umount"} {
		if _, err := exec.LookPath(tool); err != nil {
			t.Skipf("needs %s to set up a slow disk", tool)
		}
	}
	_ = exec.Command("modprobe", "dm-delay").Run()
	if out, err := exec.Command("dmsetup", "targets").CombinedOutput(); err != nil || !strings.Contains(string(out), "delay") {
		t.Skipf("needs the device mapper's delay target (dm-delay): %s", out)
	}

	base := t.TempDir()
	img := filepath.Join(base, "disk.img")
	require.NoError(t, os.WriteFile(img, nil, 0o600))
	require.NoError(t, os.Truncate(img, 3<<30))
	d := &delayedDisk{dir: filepath.Join(base, "mnt"), name: fmt.Sprintf("etcd-slow-%d", os.Getpid())}
	require.NoError(t, os.Mkdir(d.dir, 0o700))
	d.loop = run(t, "losetup", "-f", "--show", img)
	t.Cleanup(func() { run(t, "losetup", "-d", d.loop) })
	d.sectors = run(t, "blockdev", "--getsz", d.loop)
	run(t, "dmsetup", "create", d.name, "--table", d.table(0))
	t.Cleanup(func() { run(t, "dmsetup", "remove", "--retry", d.name) })
	dev := "/dev/mapper/" + d.name
	run(t, "blockdev", "--setra", "0", dev)
	run(t, "mkfs.ext4", "-q", dev)
	run(t, "mount", dev, d.dir)
	t.Cleanup(func() { run(t, "umount", d.dir) })
	return d
}

// table delays reads by readMS milliseconds and writes not at all.
func (d *delayedDisk) table(readMS int) string {
	return fmt.Sprintf("0 %s delay %s 0 %d %s 0 0", d.sectors, d.loop, readMS, d.loop)
}

func (d *delayedDisk) setReadDelay(t *testing.T, ms int) {
	run(t, "dmsetup", "suspend", "--noflush", "--nolockfs", d.name)
	run(t, "dmsetup", "reload", d.name, "--table", d.table(ms))
	run(t, "dmsetup", "resume", d.name)
}

func run(t *testing.T, name string, args ...string) string {
	t.Helper()
	out, err := exec.Command(name, args...).CombinedOutput()
	require.NoErrorf(t, err, "%s %v: %s", name, args, out)
	return strings.TrimSpace(string(out))
}

// etcdPID finds the etcd process started with the given data directory.
func etcdPID(t *testing.T, dataDir string) int {
	files, err := filepath.Glob("/proc/[0-9]*/cmdline")
	require.NoError(t, err)
	for _, f := range files {
		b, rerr := os.ReadFile(f)
		var pid int
		if rerr != nil || !strings.Contains(string(b), dataDir) {
			continue
		}
		if _, err = fmt.Sscanf(f, "/proc/%d/cmdline", &pid); err == nil && pid != os.Getpid() {
			return pid
		}
	}
	t.Fatalf("no process with data directory %s", dataDir)
	return 0
}

// pageOut writes the pages of the file that the process maps back and drops them from memory.
func pageOut(t *testing.T, pid int, path string) {
	const (
		sysPidfdOpen      = 434
		sysProcessMadvise = 440
		madvPageout       = 21
	)
	f, err := os.OpenFile(path, os.O_RDWR, 0)
	require.NoError(t, err)
	defer f.Close()
	require.NoError(t, f.Sync())
	st, err := f.Stat()
	require.NoError(t, err)

	pidfd, _, errno := syscall.Syscall(sysPidfdOpen, uintptr(pid), 0, 0)
	require.Zero(t, errno)
	defer syscall.Close(int(pidfd))
	maps, err := os.ReadFile(fmt.Sprintf("/proc/%d/maps", pid))
	require.NoError(t, err)
	for _, l := range strings.Split(string(maps), "\n") {
		var lo, hi uint64
		if !strings.HasSuffix(l, path) {
			continue
		}
		_, err = fmt.Sscanf(l, "%x-%x", &lo, &hi)
		require.NoError(t, err)
		iov := struct{ base, len uint64 }{lo, min(hi-lo, uint64(st.Size()))}
		_, _, errno = syscall.Syscall6(sysProcessMadvise, pidfd, uintptr(unsafe.Pointer(&iov)), 1, madvPageout, 0, 0)
		require.Zerof(t, errno, "process_madvise: %v", errno)
	}
	const fadvDontneed = 4
	_, _, errno = syscall.Syscall6(syscall.SYS_FADVISE64, f.Fd(), 0, 0, fadvDontneed, 0, 0)
	require.Zero(t, errno)

	m, err := syscall.Mmap(int(f.Fd()), 0, int(st.Size()), syscall.PROT_READ, syscall.MAP_SHARED)
	require.NoError(t, err)
	defer syscall.Munmap(m)
	resident := make([]byte, (len(m)+os.Getpagesize()-1)/os.Getpagesize())
	_, _, errno = syscall.Syscall(syscall.SYS_MINCORE, uintptr(unsafe.Pointer(&m[0])), uintptr(len(m)), uintptr(unsafe.Pointer(&resident[0])))
	require.Zero(t, errno)
	n := 0
	for _, r := range resident {
		n += int(r & 1)
	}
	require.Lessf(t, n, len(resident)/10, "%d of the database's %d pages are still in memory", n, len(resident))
}
