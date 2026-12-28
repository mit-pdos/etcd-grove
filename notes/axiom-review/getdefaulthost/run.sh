# run.sh OUT: boot configuration C's kernel on initrd.gz, no network
cd "$(dirname "$0")"
LD_LIBRARY_PATH=/usr/lib/x86_64-linux-gnu timeout 900 qemu-system-x86_64 -enable-kvm -cpu host -smp 8 -m 6G -nographic -no-reboot -nic none -kernel x/boot/vmlinuz-7.0.0-38-generic -initrd initrd.gz -append "console=ttyS0 quiet panic=-1" < /dev/null > $1 2>&1
