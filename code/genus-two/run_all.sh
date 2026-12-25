#!/bin/bash
# Run the paper checks, including the argument-dependent examples.
# Set PYTHON to a Python 3 interpreter with numpy, scipy, sympy, mpmath and cypari2.
set -eu
cd "$(dirname "$0")"
logdir="$PWD/logs"
mkdir -p "$logdir/yukie"
status=0
run_check() {
    local script=$1 log="$logdir/${1%.py}.log" result=0
    shift
    echo "== $script $*"
    (cd "$(dirname "$script")" && timeout "${TMO:-900}" "${PYTHON:-python3}" "${script##*/}" "$@") > "$log" 2>&1 || result=$?
    echo "   exit $result"
    if (( result != 0 )); then
        echo "   See $log" >&2
        status=1
    else
        case "$script" in
            I2_lat.py) cat "mc_${1}_${3}.txt" >> "$log" ;;
            gauss_minsub.py) cat "gms_${1}.txt" >> "$log" ;;
        esac
    fi
}

for script in *.py; do
    case "$script" in
        D2hat.py)          run_check "$script" 1 200 ;;
        I2_lat.py)         run_check "$script" M 1000 1 ;;
        gauss_minsub.py)   run_check "$script" 1 2000 ;;
        subreg.py)         run_check "$script" +-+-+ ;;
        subreg_complex.py) run_check "$script" r1 ;;
        *)                 run_check "$script" ;;
    esac
done

# Generate lattice restrictions and quadrature inputs before their consumers.
for script in lat15 lat_restrict lat_cells yk2adic yk_elem yk_table yk_assemble; do
    run_check "yukie/$script.py"
done
for script in yukie/*.py; do
    case "${script##*/}" in
        lat15.py|lat_restrict.py|lat_cells.py|yk2adic.py|yk_elem.py|yk_table.py|yk_assemble.py) continue ;;
        yk_Tlaurent.py) run_check "$script" Phi311 2 0.5 0.5 ;;
        yk_Zplus.py)    run_check "$script" Phi311 1 16 12 ;;
        yk_conv.py)     run_check "$script" 1 1 Phi311 Z ;;
        yk_regcheck.py) run_check "$script" 2 1.5 Phi311 ;;
        yk_shape.py)    run_check "$script" hatPhi221 11.313708498984761 4 2 CT1 ;;
        yk_xi.py)       run_check "$script" Phi311 2 0.25,0.5 0.5,0.4 0.15,0.8 0.4,0.2 0.1,1.5 ;;
        *)              run_check "$script" ;;
    esac
done
exit "$status"
