# Demo assets

`demo.gif` and `preview.png` (1280×640, the repository's social preview) are
recorded from real `ralc` runs with [vhs](https://github.com/charmbracelet/vhs).
To regenerate them from this directory:

```sh
docker build -t ral-vhs -f Dockerfile.vhs .
mkdir -p out work && cp ../../examples/rejected/contracts/oversell.ral .
docker run --rm -v "$PWD/demo.tape:/vhs/demo.tape:ro" -v "$PWD/oversell.ral:/src/oversell.ral:ro" \
  -v "$PWD/out:/vhs/out" -v "$PWD/work:/work" ral-vhs demo.tape
docker run --rm -v "$PWD/preview.tape:/vhs/demo.tape:ro" -v "$PWD/preview.sh:/src/preview.sh:ro" \
  -v "$PWD/oversell.ral:/src/oversell.ral:ro" -v "$PWD/out:/vhs/out" -v "$PWD/work:/work" ral-vhs demo.tape
```
