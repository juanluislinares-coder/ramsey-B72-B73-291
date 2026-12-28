# El número de Ramsey de libros R(B_72, B_73) es 291

Juan Luis Linares O. (ORCID https://orcid.org/0009-0007-6510-8409) · 26 de diciembre de 2026 · S1N · Versión en español del 28 de diciembre de 2026

B_k es el libro de k páginas, es decir, k triángulos que comparten una arista. Este paquete da una coloración en rojo y azul de K_290 sin B_72 rojo ni B_73 azul. Junto con la cota superior R(B_{n-1}, B_n) <= 4n-1 de Rousseau y Sheehan (1978), esto demuestra que R(B_72, B_73) = 291, el caso n = 73. Se sabía que el valor era 290 o 291.

| Archivo | Contenido |
|---|---|
| Ramsey290_es.pdf, Ramsey290_es.tex | Nota de dos páginas con la construcción y una comprobación con 72 desigualdades enteras |
| Ramsey290.pdf, Ramsey290.tex | La misma nota en inglés |
| README.md | Esta página en inglés |
| A_R3411929_m145.txt, B_CERO_290.txt | Los dos conjuntos de residuos módulo 145 (la primera letra es un rótulo) |
| verify.py | Comprobación independiente en Python, sin dependencias |
| verificar.s1n | Comprobación exhaustiva independiente en S1N-PROG |
| Ramsey290.lean | Demostración en Lean 4 de las dos cotas |
| SHA256SUMS.txt | Sumas de control de los archivos |

## Comprobación rápida

    python3 verify.py
    shasum -a 256 -c SHA256SUMS.txt

El programa necesita Python 3.10 o posterior y tarda alrededor de un segundo. Construye la coloración y examina las 41 905 aristas. Los conteos esperados son 20 880 aristas rojas con a lo sumo 71 páginas y 21 025 aristas azules con a lo sumo 72 páginas.

## Demostración formal

Ramsey290.lean importa Mathlib y contiene los dos conjuntos y todas las definiciones. El entorno verificado usó Lean 4.29.1 y la revisión 5e932f97dd25535344f80f9dd8da3aab83df0fe6 de Mathlib. Desde un proyecto de Lean con esa revisión de Mathlib compilada, ejecutar

    lake env lean /ruta/a/Ramsey290.lean

Para ver las dependencias, agregar la línea siguiente a una copia de trabajo y ejecutar Lean de nuevo. Los axiomas esperados son propext, Classical.choice y Quot.sound.

    #print axioms ramsey_B72_B73_eq_291

El teorema enuncia directamente las dos cotas consecutivas. Alguna coloración en rojo y azul de las aristas de K_290 evita ambos libros, y toda coloración en rojo y azul de las aristas de K_291 tiene una arista roja con al menos 72 páginas rojas o una arista azul con al menos 73 páginas azules. En el archivo, una coloración es una función booleana simétrica de dos vértices. La cota superior es de Rousseau y Sheehan. El archivo la demuestra de nuevo en vez de suponerla. La demostración compilada también se comprobó con leanchecker.

## Procedencia

Juan Luis Linares O. dirigió el trabajo con su sistema S1N. La asistencia de inteligencia artificial fue de Claude, Gemini y OpenAI Codex. La coloración se halló con una búsqueda por computador en una GPU. La demostración no depende de la búsqueda.

Casos relacionados del mismo autor: R(B_63, B_64) = 255 (https://doi.org/10.5281/zenodo.25422277), R(B_64, B_65) = 259 (https://doi.org/10.5281/zenodo.25432296) y R(B_67, B_68) = 271 (https://doi.org/10.5281/zenodo.25654939).

Licencia: CC BY 4.0.
