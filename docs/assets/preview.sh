#!/usr/bin/env bash
c=$(ralc check --no-receipts /work/oversell.ral 2>&1 | grep -o 'counterexample: q = 1, row.stock = 0')
printf '\n  \033[1;38;5;117mRAL\033[0m\n\n'
printf '  Programs that cannot be proved correct\n  do not compile.\n\n'
printf '  \033[38;5;244m$ ralc check oversell.ral\033[0m\n'
printf '  \033[38;5;211m%s\033[0m\n\n' "$c"
printf '  \033[38;5;244mgithub.com/corvin-sh/ral\033[0m\n'
